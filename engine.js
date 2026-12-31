/*
 * 碰碰棋 规则引擎（规范版 2.2）
 * 纯逻辑、无界面依赖：浏览器下挂到 window.PPQ，Node 下 module.exports。
 *
 * 规则要点：
 *  - 9x9 棋盘，列 A-I，行 1-9；黑方大本营 A 列，白方大本营 I 列；黑先。
 *  - 每回合：在己方大本营空格“投放”一枚己子，或把己方一枚棋子走到上下左右相邻的空格。
 *  - 动作棋子（及之后每个刚“落地”的棋子）会把四邻的棋子撞飞：被撞子沿远离触发子的方向飞 2 格；
 *    飞出棋盘则出局；落在有子的格子上则覆盖（吃掉）原棋子。
 *  - 碰撞按“波”同步结算：同一波被撞飞的棋子同时飞出、同时落地，落地后才轮到下一波。
 *    同波多子到达同一格：同色只留一枚；异色白子覆盖黑子。后到的（之后波次的）子覆盖先到的。
 *  - 结算完毕后：己子出现在对方大本营即获胜；双方同时入营（都在对方大本营有子）时判白方胜。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.PPQ = factory();
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  var N = 9;
  var EMPTY = 0, BLACK = 1, WHITE = 2, DRAW = 3;
  var DIRS = [[-1, 0], [1, 0], [0, -1], [0, 1]]; // 上 下 左 右（与原 C 程序方向顺序一致）
  var MAX_SETTLE = 4096; // 防止病态级联的保险丝

  function idx(r, c) { return r * N + c; }
  function inBoard(r, c) { return r >= 0 && r < N && c >= 0 && c < N; }
  function label(i) { return String.fromCharCode(65 + (i % N)) + (Math.floor(i / N) + 1); }
  function fromLabel(s) {
    if (typeof s !== 'string') return -1;
    s = s.trim().toUpperCase();
    if (!/^[A-I][1-9]$/.test(s)) return -1;
    return idx(parseInt(s[1], 10) - 1, s.charCodeAt(0) - 65);
  }
  function homeCol(player) { return player === BLACK ? 0 : 8; }
  function enemyCol(player) { return player === BLACK ? 8 : 0; }
  function isHome(i, player) { return (i % N) === homeCol(player); }

  /* ---------- 碰撞结算（同步波次，规范版 2.2） ----------
   * 第 1 波由动作子撞出；第 k+1 波由第 k 波落地的子（每格最后留下的那枚）撞出。
   * 同一波内的被撞子同时离位、同时落位：
   *   - 落点已有子（原有的或更早波次落的）→ 被覆盖（吃子）；
   *   - 多枚棋子同波到达同一格 → 同色只留一枚，异色白子覆盖黑子；
   *   - 飞出棋盘 → 出局。
   * 几何性质：落点 = 触发子 + 3×方向，所以所有落点及后续触发子都与首枚触发子行、列同余
   * (mod 3)：同波两个触发子至少相距 3 格 → 不存在“一枚棋子同波被两边同时撞”的歧义，
   * 同波冲突只有“多子同格到达”；被撞子离位前所在的格也不会与任何落点重合。
   */
  function settle(board, r, c, events, ctx) {
    var triggers = [idx(r, c)];
    var wave = 0;
    while (triggers.length) {
      var bumped = [];
      for (var t = 0; t < triggers.length; t++) {
        var tr = Math.floor(triggers[t] / N), tc = triggers[t] % N;
        for (var k = 0; k < 4; k++) {
          var dr = DIRS[k][0], dc = DIRS[k][1];
          var nr = tr + dr, nc = tc + dc;
          if (!inBoard(nr, nc)) continue;
          var si = idx(nr, nc);
          var stone = board[si];
          if (stone === EMPTY) continue;
          bumped.push({ si: si, nr: nr, nc: nc, dr: dr, dc: dc, stone: stone });
        }
      }
      if (!bumped.length) break;
      for (var i = 0; i < bumped.length; i++) {
        board[bumped[i].si] = EMPTY;
        if (++ctx.steps > MAX_SETTLE) throw new Error('collision cascade did not terminate');
      }
      var dests = [], byDest = {};
      for (i = 0; i < bumped.length; i++) {
        var Bm = bumped[i];
        var fr = Bm.nr + 2 * Bm.dr, fc = Bm.nc + 2 * Bm.dc;
        if (!inBoard(fr, fc)) {
          if (events) events.push({ t: 'bump', w: wave, from: Bm.si, to: -1, dr: Bm.dr, dc: Bm.dc, stone: Bm.stone, captured: 0, off: true, sim: 1 });
          continue;
        }
        var fi = idx(fr, fc);
        var g = byDest[fi];
        if (!g) { g = byDest[fi] = { fi: fi, arr: [] }; dests.push(g); }
        g.arr.push(Bm);
      }
      var next = [];
      for (var d = 0; d < dests.length; d++) {
        var G = dests[d], arr = G.arr, n = arr.length, j;
        var nW = 0;
        for (i = 0; i < n; i++) if (arr[i].stone === WHITE) nW++;
        var survivor = nW > 0 ? WHITE : BLACK; // 有白留白（异色时白覆盖黑），全黑留黑
        var order = arr;
        if (nW > 0 && nW < n) { // 异色同波到达：黑子先落，留下的白子最后落（事件回放时终态正确）
          order = [];
          for (j = 0; j < n; j++) if (arr[j].stone === BLACK) order.push(arr[j]);
          for (j = 0; j < n; j++) if (arr[j].stone === WHITE) order.push(arr[j]);
        }
        var occ = board[G.fi];
        for (j = 0; j < n; j++) {
          if (events) events.push({
            t: 'bump', w: wave, from: order[j].si, to: G.fi, dr: order[j].dr, dc: order[j].dc,
            stone: order[j].stone, captured: j === 0 ? occ : order[j - 1].stone, off: false, sim: n
          });
        }
        board[G.fi] = survivor;
        next.push(G.fi);
      }
      triggers = next;
      wave++;
    }
  }

  /* 判定胜负：看结算后的棋盘。双方同时入营（都在对方大本营有子）→ 判白方胜（对后手的补偿） */
  function judge(board) {
    var blackInI = false, whiteInA = false;
    for (var r = 0; r < N; r++) {
      if (board[idx(r, 8)] === BLACK) blackInI = true;
      if (board[idx(r, 0)] === WHITE) whiteInA = true;
    }
    if (blackInI && whiteInA) return WHITE;
    if (blackInI) return BLACK;
    if (whiteInA) return WHITE;
    return 0;
  }

  /* 执行一步（就地修改 board），返回胜者代码（0 表示未结束） */
  function execMove(board, turn, mv, events) {
    var ctx = { steps: 0 };
    if (mv.type === 'add') {
      board[mv.to] = turn;
      if (events) events.push({ t: 'add', to: mv.to, stone: turn });
      settle(board, Math.floor(mv.to / N), mv.to % N, events, ctx);
    } else {
      var stone = board[mv.from];
      board[mv.from] = EMPTY;
      board[mv.to] = turn;
      if (events) events.push({ t: 'step', from: mv.from, to: mv.to, stone: stone });
      settle(board, Math.floor(mv.to / N), mv.to % N, events, ctx);
    }
    return judge(board);
  }

  function newGame() {
    return { board: new Array(N * N).fill(EMPTY), turn: BLACK, winner: 0, plies: 0 };
  }

  function legalMoves(state) {
    var b = state.board, turn = state.turn, out = [];
    var hc = homeCol(turn);
    for (var r = 0; r < N; r++) {
      var i = idx(r, hc);
      if (b[i] === EMPTY) out.push({ type: 'add', to: i });
    }
    for (var p = 0; p < N * N; p++) {
      if (b[p] !== turn) continue;
      var pr = Math.floor(p / N), pc = p % N;
      for (var k = 0; k < 4; k++) {
        var nr = pr + DIRS[k][0], nc = pc + DIRS[k][1];
        if (inBoard(nr, nc) && b[idx(nr, nc)] === EMPTY) out.push({ type: 'move', from: p, to: idx(nr, nc) });
      }
    }
    return out;
  }

  function isLegal(state, mv) {
    if (!mv) return false;
    var b = state.board, turn = state.turn;
    if (mv.type === 'add') {
      return mv.to >= 0 && mv.to < N * N && b[mv.to] === EMPTY && isHome(mv.to, turn);
    }
    if (mv.type === 'move') {
      if (mv.from < 0 || mv.from >= N * N || mv.to < 0 || mv.to >= N * N) return false;
      if (b[mv.from] !== turn || b[mv.to] !== EMPTY) return false;
      var dr = Math.floor(mv.to / N) - Math.floor(mv.from / N);
      var dc = (mv.to % N) - (mv.from % N);
      return (dr === 0 && (dc === 1 || dc === -1)) || (dc === 0 && (dr === 1 || dr === -1));
    }
    return false;
  }

  /* 应用一步，返回新状态与可视化事件序列 */
  function applyMove(state, mv, opts) {
    if (!isLegal(state, mv)) throw new Error('illegal move');
    var events = (opts && opts.events === false) ? null : [];
    var board = state.board.slice();
    var w = execMove(board, state.turn, mv, events);
    var ns = { board: board, turn: 3 - state.turn, winner: w, plies: state.plies + 1 };
    return { state: ns, events: events || [] };
  }

  function keyOf(state) { return state.board.join('') + '|' + state.turn; }

  return {
    N: N, EMPTY: EMPTY, BLACK: BLACK, WHITE: WHITE, DRAW: DRAW,
    DIRS: DIRS,
    idx: idx, label: label, fromLabel: fromLabel, homeCol: homeCol, enemyCol: enemyCol, isHome: isHome,
    newGame: newGame, legalMoves: legalMoves, isLegal: isLegal, applyMove: applyMove,
    execMove: execMove, judge: judge, keyOf: keyOf
  };
});
