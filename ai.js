/*
 * 碰碰棋 AI（单机对弈用）
 * 依赖 engine.js：浏览器下读 window.PPQ，Node 下 require('./engine.js')。
 * 对外接口：PPQAI.chooseMove(state, level) -> {type:'add',to} | {type:'move',from,to}
 *   level 1 入门：2 层搜索（会防对方一步胜）+ 较大随机扰动
 *   level 2 普通：迭代加深到 4 层（α-β 剪枝 + 置换表 + 威胁延伸）
 *   level 3 进阶：迭代加深到 6 层（α-β 剪枝 + 置换表 + 威胁延伸）
 *   level 4 入神：迭代加深到 12 层（α-β 剪枝 + 置换表 + 2 层威胁延伸），
 *                带时间/节点预算（4e6 节点/3s），超时退回上一层的结果
 * 2–4 级会在最佳着法附近（分差 ≤ NEAR_MARGIN）随机择一以增加变化；
 * 和棋按 DRAW_PEN 记分（对走出重复局面的那一方略亏），opts.rep 传入对局历史局面计数后，
 * 搜索内部（根着法 + 深层搜索路径）都按“同一局面第 3 次出现＝和棋”判定，
 * 从而既不在优势时被对手用重复和棋脱身，也不在局势不亏时主动走向和棋。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.PPQAI = factory(root.PPQ);
})(typeof globalThis !== 'undefined' ? globalThis : this, function (PPQ) {
  'use strict';

  var N = PPQ.N, EMPTY = PPQ.EMPTY, BLACK = PPQ.BLACK, WHITE = PPQ.WHITE;
  var WIN = 1000000;
  // 黑子在 A..I 各列的分值（白子取镜像 COL_VAL[8-c]；I 列=终局，不在静态评估里计分）
  var COL_VAL = [0.0, 0.3, 0.6, 1.0, 1.5, 2.2, 3.3, 4.5, 0];
  var THREAT_PENALTY = 2.5; // 叶节点上“轮到走的一方以外的那方存在一步胜”的扣分
  var DRAW_PEN = 0.5;       // 三次重复和棋的等效分值（略差于均势 → 局势不亏时不主动求和）
  var NEAR_MARGIN = 0.3;    // 根着法随机挑选：与最佳着法分差不超过此值都可能被选中
  var ABORT = { abort: true };

  function now() {
    return (typeof performance !== 'undefined' && performance.now) ? performance.now() : Date.now();
  }

  /* ---------- 静态评估 ---------- */

  // 一步获胜检测（叶节点静态评估用的近似判定，不追求完备）。对行棋方 p，
  // 记目标列 g、预备列 pre=g∓1、发射列 launch=g∓2、触发列 trig=g∓3、后列 behind=g∓4：
  //  A. 己子在 pre 且 (r,g) 为空 → 直接走进 g；
  //  B. 己子在 launch 且 (r,trig) 为空，且有己子能从 behind 或上下相邻的 trig 走进 trig
  //     → 触发子撞飞 launch 子落进 g。
  function hasWinInOne(b, p) {
    var s = (p === BLACK) ? 1 : -1;
    var g = (p === BLACK) ? 8 : 0;
    var pre = g - s, launch = g - 2 * s, trig = g - 3 * s, behind = g - 4 * s;
    for (var r = 0; r < N; r++) {
      var row = r * N;
      if (b[row + pre] === p && b[row + g] === EMPTY) return true;
      if (b[row + launch] === p && b[row + trig] === EMPTY) {
        if (b[row + behind] === p) return true;
        if (r > 0 && b[row - N + trig] === p) return true;
        if (r < N - 1 && b[row + N + trig] === p) return true;
      }
    }
    return false;
  }

  // 纯列分（不含威胁项）
  function staticScore(b, turn) {
    var score = 0;
    for (var i = 0; i < N * N; i++) {
      var v = b[i];
      if (v === EMPTY) continue;
      var c = i % N;
      if (v === BLACK) score += (turn === BLACK ? 1 : -1) * COL_VAL[c];
      else score += (turn === WHITE ? 1 : -1) * COL_VAL[N - 1 - c];
    }
    return score;
  }

  // 以“轮到走的一方”turn 的视角打分
  function evaluate(b, turn) {
    if (hasWinInOne(b, turn)) return WIN - 3000;
    var score = staticScore(b, turn);
    if (hasWinInOne(b, 3 - turn)) score -= THREAT_PENALTY;
    return score;
  }

  /* ---------- Zobrist 哈希（48 位，两个 32 位表拼成） ---------- */

  var Z1 = new Uint32Array(N * N * 2), Z2 = new Uint32Array(N * N * 2);
  var TK = new Uint32Array(4); // 轮到谁走
  (function () {
    var s = 0x2545f491;
    function rnd() {
      s = (s + 0x6d2b79f5) | 0;
      var t = Math.imul(s ^ (s >>> 15), 1 | s);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return (t ^ (t >>> 14)) >>> 0;
    }
    for (var i = 0; i < Z1.length; i++) { Z1[i] = rnd(); Z2[i] = rnd(); }
    for (i = 0; i < 4; i++) TK[i] = rnd();
  }());

  function hashOf(b, turn) {
    var h1 = TK[turn], h2 = TK[turn + 2];
    for (var i = 0, j = 0; i < N * N; i++, j += 2) {
      var v = b[i];
      if (v === EMPTY) continue;
      var k = j + v - 1;
      h1 ^= Z1[k]; h2 ^= Z2[k];
    }
    return h1 * 65536 + (h2 & 0xFFFF);
  }

  // 把 PPQ.keyOf 的字符串键（board.join('')+'|'+turn）折算成与 hashOf 相同的哈希
  function hashOfKeyStr(k) {
    var bar = k.length - 2, turn = k.charCodeAt(bar + 1) - 48;
    var h1 = TK[turn], h2 = TK[turn + 2];
    for (var i = 0, j = 0; i < bar; i++, j += 2) {
      var v = k.charCodeAt(i) - 48;
      if (v === 0) continue;
      var q = j + v - 1;
      h1 ^= Z1[q]; h2 ^= Z2[q];
    }
    return h1 * 65536 + (h2 & 0xFFFF);
  }

  /* ---------- 搜索 ---------- */

  function colValOf(turn, mv, to) {
    var c = to % N;
    return turn === BLACK ? COL_VAL[c] : COL_VAL[N - 1 - c];
  }

  // 走法排序键：推进越深越优先；己子被撞回或送死的走法随后由搜索纠正
  function orderKey(turn, mv) {
    if (mv.type === 'add') return 0.01;
    return colValOf(turn, mv, mv.to) - colValOf(turn, mv, mv.from);
  }

  function sameMove(a, c) {
    if (!a || !c || a.type !== c.type) return false;
    if (a.type === 'add') return a.to === c.to;
    return a.from === c.from && a.to === c.to;
  }

  function orderMoves(turn, moves, first) {
    var n = moves.length;
    if (n < 2) return moves;
    var tagged = new Array(n);
    for (var i = 0; i < n; i++) tagged[i] = { mv: moves[i], k: orderKey(turn, moves[i]) };
    tagged.sort(function (a, c) { return c.k - a.k; });
    var out = new Array(n);
    for (i = 0; i < n; i++) out[i] = tagged[i].mv;
    if (first) {
      for (i = 0; i < n; i++) {
        if (sameMove(out[i], first)) { out.splice(i, 1); out.unshift(first); break; }
      }
    }
    return out;
  }

  function negamax(b, turn, depth, alpha, beta, ctx) {
    if (++ctx.nodes > ctx.limit) throw ABORT;
    if ((ctx.nodes & 1023) === 0 && now() > ctx.deadline) throw ABORT;
    var key = hashOf(b, turn);
    var pc = ctx.path.get(key) || 0;
    // 本局面在实际对局里已出现 hist 次、当前搜索路径上又出现 pc 次：
    // 走到这里意味着父节点那一步造成了第 3 次出现 → 判和。
    // 和棋对“走出重复局面的那一方”记 -drawPen，故本节点（父方对手行棋）视角为 +drawPen。
    if (pc + (ctx.hist ? (ctx.hist.get(key) || 0) : 0) >= 2) { ctx.repHits++; return ctx.drawPen; }
    if (depth <= 0) {
      if (hasWinInOne(b, turn)) return WIN - 3000;
      // 对方有一步胜威胁：继续延长（普通/进阶 1 层、入神 2 层），看轮到走的一方能否化解
      if (depth <= -ctx.ext || !hasWinInOne(b, 3 - turn)) return evaluate(b, turn);
    }
    var e = ctx.tt.get(key);
    var origAlpha = alpha, ttMv = null;
    if (e) {
      if (e.d >= depth) {
        if (e.f === 0) return e.s;
        if (e.f === 1) { if (e.s > alpha) alpha = e.s; }
        else if (e.s < beta) beta = e.s;
        if (alpha >= beta) return e.s;
      }
      ttMv = e.mv;
    }
    var moves = orderMoves(turn, PPQ.legalMoves({ board: b, turn: turn }), ttMv);
    var n = moves.length;
    if (n === 0) return -(WIN - 500); // 无子可动：判负
    var best = -Infinity, bestMv = null;
    ctx.path.set(key, pc + 1);
    try {
      for (var k = 0; k < n; k++) {
        var mv = moves[k];
        var nb = b.slice();
        var w = PPQ.execMove(nb, turn, mv, null);
        var sc;
        if (w === turn) { best = WIN - (100 - depth); bestMv = mv; break; } // 立即获胜：本层最优
        if (w === 3 - turn) sc = -(WIN - (100 - depth)); // 走完直接送对方获胜
        else sc = -negamax(nb, 3 - turn, depth - 1, -beta, -alpha, ctx);
        if (sc > best) { best = sc; bestMv = mv; }
        if (best > alpha) alpha = best;
        if (alpha >= beta) break;
      }
    } finally {
      if (pc) ctx.path.set(key, pc); else ctx.path.delete(key);
    }
    ctx.tt.set(key, { d: depth, s: best, f: best <= origAlpha ? 2 : (best >= beta ? 1 : 0), mv: bestMv });
    return best;
  }

  // 走完这一步后是否形成“同一局面第 3 次出现”（按规则判和棋）
  function repDraw(ctx, nb, turnAfter) {
    var yes = !!(ctx.rep && ctx.rep[nb.join('') + '|' + turnAfter] >= 2);
    if (yes) ctx.repHits++;
    return yes;
  }

  // 根节点全量打分（1 级用：不做根层剪枝，便于按分数做难度扰动）
  function rootScores(b, turn, depth, ctx) {
    var moves = orderMoves(turn, PPQ.legalMoves({ board: b, turn: turn }), null);
    var out = [];
    for (var i = 0; i < moves.length; i++) {
      if (now() > ctx.deadline) throw ABORT;
      var nb = b.slice();
      var w = PPQ.execMove(nb, turn, moves[i], null);
      var sc;
      if (w === turn) sc = WIN - (100 - depth);
      else if (w === 3 - turn) sc = -(WIN - (100 - depth));
      else {
        sc = -negamax(nb, 3 - turn, depth - 1, -Infinity, Infinity, ctx);
        if (repDraw(ctx, nb, 3 - turn)) sc = -ctx.drawPen; // 走成三次重复＝和棋
      }
      out.push({ mv: moves[i], score: sc });
    }
    return out;
  }

  // 2/3/4 级根节点：α-β 剪枝，只保留最佳着法
  function rootSearch(b, turn, depth, ctx, firstMv) {
    var moves = orderMoves(turn, PPQ.legalMoves({ board: b, turn: turn }), firstMv);
    var alpha = -Infinity, bestSc = -Infinity, bestMv = moves.length ? moves[0] : null;
    for (var k = 0; k < moves.length; k++) {
      if (now() > ctx.deadline) throw ABORT;
      var mv = moves[k];
      var nb = b.slice();
      var w = PPQ.execMove(nb, turn, mv, null);
      var sc;
      if (w === turn) { bestSc = WIN - (100 - depth); bestMv = mv; break; }
      if (w === 3 - turn) sc = -(WIN - (100 - depth));
      else {
        sc = -negamax(nb, 3 - turn, depth - 1, -Infinity, -alpha, ctx);
        if (repDraw(ctx, nb, 3 - turn)) sc = -ctx.drawPen; // 走成三次重复＝和棋
      }
      if (sc > bestSc) { bestSc = sc; bestMv = mv; }
      if (sc > alpha) alpha = sc;
    }
    return { mv: bestMv, score: bestSc };
  }

  // 在最终深度上找出所有与最佳着法分差不超过 margin 的根着法（含最佳着法本身），
  // 供随机择一以增加变化（避免每局都走一模一样的棋）
  function rootCandidates(b, turn, depth, ctx, rootBest, margin) {
    var moves = PPQ.legalMoves({ board: b, turn: turn });
    var out = [rootBest.mv];
    var thr = rootBest.score - margin;
    for (var i = 0; i < moves.length; i++) {
      var mv = moves[i];
      if (sameMove(mv, rootBest.mv)) continue;
      var nb = b.slice();
      var w = PPQ.execMove(nb, turn, mv, null);
      if (w === turn) { out.push(mv); continue; }
      if (w === 3 - turn) continue;
      var sc;
      if (repDraw(ctx, nb, 3 - turn)) sc = -ctx.drawPen;
      else {
        try {
          sc = -negamax(nb, 3 - turn, depth - 1, -Infinity, -thr, ctx);
        } catch (e) {
          if (e === ABORT) return out;
          throw e;
        }
      }
      if (sc > thr) out.push(mv);
    }
    return out;
  }

  function chooseMove(state, level, opts) {
    level = level || 2;
    opts = opts || {};
    var b = state.board, turn = state.turn;
    var moves = PPQ.legalMoves(state);
    if (moves.length === 0) return null;
    var stats = { depth: 0, nodes: 0, ms: 0, repHits: 0 };
    var t_start = now();
    var rep = opts.rep || null;
    // 把对局历史里各局面出现次数折成哈希计数，供搜索内部识别“再走就是第三次重复”
    var hist = null;
    if (rep) {
      hist = new Map();
      for (var rk in rep) {
        var rc = rep[rk];
        if (!(rc > 0)) continue;
        var hk = hashOfKeyStr(rk), old = hist.get(hk) || 0;
        if (rc > old) hist.set(hk, rc);
      }
    }

    // 一步胜直接选（含所有难度）
    for (var i = 0; i < moves.length; i++) {
      var tb = b.slice();
      if (PPQ.execMove(tb, turn, moves[i], null) === turn) {
        stats.depth = 1; stats.ms = now() - t_start; stats.instantWin = true;
        lastStats = stats;
        return moves[i];
      }
    }

    var useAB = level >= 2;
    var ext = level >= 4 ? 2 : 1;
    var maxDepth = opts.maxDepth || (level >= 4 ? 12 : (level === 3 ? 6 : (level === 2 ? 4 : 2)));
    var budget = level >= 4 ? { nodes: 4000000, time: 3000 }
      : (level === 3 ? { nodes: 1000000, time: 1000 }
      : (level === 2 ? { nodes: 400000, time: 600 }
      : { nodes: 150000, time: 400 }));
    if (opts.nodeLimit) budget.nodes = opts.nodeLimit;
    if (opts.timeLimit) budget.time = opts.timeLimit;
    var start = now();
    var tt = new Map();
    var latest = null;   // 1/2 级：根层全部着法的分数
    var rootBest = null; // 3 级：当前完整深度的最佳着法
    for (var d = stats.depth + 1; d <= maxDepth; d++) {
      var ctx = { nodes: 0, repHits: 0, limit: budget.nodes - stats.nodes, deadline: start + budget.time, tt: tt, ext: ext, rep: rep, drawPen: DRAW_PEN, hist: hist, path: new Map() };
      try {
        if (useAB) rootBest = rootSearch(b, turn, d, ctx, rootBest ? rootBest.mv : null);
        else latest = rootScores(b, turn, d, ctx);
        stats.nodes += ctx.nodes;
        stats.repHits += ctx.repHits;
        stats.depth = d;
      } catch (e) {
        if (e !== ABORT) throw e;
        stats.nodes += ctx.nodes;
        stats.repHits += ctx.repHits;
        break;
      }
    }
    if (useAB && rootBest && stats.depth >= 1) {
      // 在最佳着法附近随机择一：打破固定招法，并在不亏时避开三次重复和棋
      var sctx = {
        nodes: 0, repHits: 0,
        limit: Math.max(2000, Math.round(budget.nodes * 0.35)),
        deadline: now() + Math.round(budget.time * 0.5),
        tt: tt, ext: ext, rep: rep, drawPen: DRAW_PEN, hist: hist, path: new Map()
      };
      var cands = rootCandidates(b, turn, stats.depth, sctx, rootBest, NEAR_MARGIN);
      stats.nodes += sctx.nodes;
      stats.repHits += sctx.repHits;
      stats.score = rootBest.score;
      stats.cands = cands.length;
      stats.ms = now() - t_start;
      lastStats = stats;
      return cands[Math.floor(Math.random() * cands.length)];
    }
    stats.ms = now() - t_start;
    lastStats = stats;
    if (useAB) return rootBest ? rootBest.mv : moves[0];
    if (!latest) { // 极端情况：时间耗尽前连根层都没跑完（几乎不可能），退回静态排序第一
      latest = moves.map(function (mv) { return { mv: mv, score: orderKey(turn, mv) }; });
    }

    var jitter = level >= 2 ? 0 : 0.7;
    var bestScore = -Infinity, best = [];
    for (i = 0; i < latest.length; i++) {
      var s = latest[i].score + (jitter ? (Math.random() * 2 - 1) * jitter : 0);
      if (s > bestScore + 1e-9) { bestScore = s; best = [latest[i].mv]; }
      else if (s >= bestScore - 1e-9) best.push(latest[i].mv);
    }
    return best[Math.floor(Math.random() * best.length)];
  }

  var lastStats = null;

  return {
    chooseMove: chooseMove,
    evaluate: evaluate,
    hasWinInOne: hasWinInOne,
    COL_VAL: COL_VAL,
    get lastStats() { return lastStats; }
  };
});
