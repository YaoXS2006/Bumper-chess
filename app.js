/* 碰碰棋 · 单机对弈界面逻辑（依赖 engine.js 的 window.PPQ 与 ai.js 的 window.PPQAI） */
(function () {
  'use strict';

  var PPQ = window.PPQ, AI = window.PPQAI;
  var N = PPQ.N, EMPTY = PPQ.EMPTY, BLACK = PPQ.BLACK, WHITE = PPQ.WHITE, DRAW = PPQ.DRAW;

  function $(id) { return document.getElementById(id); }
  var boardEl = $('board'), fxLayer = $('fxLayer'), banner = $('banner');

  var S = {
    game: null,            // { board, turn, winner, plies }
    mode: 'pve',           // 'pvp' | 'pve'
    humanColor: BLACK,     // 人机对战时玩家执子
    level: 2,              // 电脑难度 1/2/3
    history: [],           // [{ state, move, key, desc }]
    rep: {},               // 局面 key -> 出现次数
    selection: -1,
    busy: false,           // 动画或电脑思考中，屏蔽点击
    thinking: false,       // 电脑正在思考
    anim: true,
    lastMove: null,
    endReason: '',
    aiToken: 0
  };
  if (window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches) S.anim = false;

  var sqEls = new Array(N * N);

  /* ---------- 棋盘 DOM ---------- */

  function buildBoard() {
    boardEl.innerHTML = '';
    var corner = document.createElement('div');
    corner.className = 'hdr corner';
    boardEl.appendChild(corner);
    for (var c = 0; c < N; c++) {
      var h = document.createElement('div');
      h.className = 'hdr col';
      var letter = String.fromCharCode(65 + c);
      if (c === 0) {
        h.classList.add('home-black');
        h.title = 'A 列：黑方大本营（黑棋投放点）';
        h.innerHTML = '<span class="col-letter">' + letter + '</span><span class="col-tag">黑营</span>';
      } else if (c === N - 1) {
        h.classList.add('home-white');
        h.title = 'I 列：白方大本营（白棋投放点）';
        h.innerHTML = '<span class="col-letter">' + letter + '</span><span class="col-tag">白营</span>';
      } else {
        h.innerHTML = '<span class="col-letter">' + letter + '</span>';
      }
      boardEl.appendChild(h);
    }
    for (var r = 0; r < N; r++) {
      var rh = document.createElement('div');
      rh.className = 'hdr row';
      rh.textContent = String(r + 1);
      boardEl.appendChild(rh);
      for (var cc = 0; cc < N; cc++) {
        var i = r * N + cc;
        var sq = document.createElement('button');
        sq.type = 'button';
        sq.className = 'sq' + (cc === 0 ? ' in-a' : (cc === N - 1 ? ' in-i' : ''));
        sq.dataset.i = String(i);
        sq.setAttribute('aria-label', PPQ.label(i));
        boardEl.appendChild(sq);
        sqEls[i] = sq;
      }
    }
  }

  /* ---------- 规则辅助 ---------- */

  // 轮到 state.turn 的一方是否存在一步直接获胜的着法
  function hasWinInOne(state) {
    var ms = PPQ.legalMoves(state);
    for (var i = 0; i < ms.length; i++) {
      var nb = state.board.slice();
      if (PPQ.execMove(nb, state.turn, ms[i], null) === state.turn) return true;
    }
    return false;
  }

  function wouldLose(mv) {
    // 走完这一步是否会让对方立即获胜（仅作提示用）：
    // 对方当场判胜（自己把对方棋子撞进己方大本营等），或走完后对方下一步即有获胜着法
    try {
      var r = PPQ.applyMove(S.game, mv, { events: false });
      if (r.state.winner !== 0) return r.state.winner !== S.game.turn;
      return hasWinInOne(r.state);
    } catch (e) { return false; }
  }

  function winReason(b, winner) {
    var blackInI = false, whiteInA = false;
    for (var r = 0; r < N; r++) {
      if (b[r * N + 8] === BLACK) blackInI = true;
      if (b[r * N + 0] === WHITE) whiteInA = true;
    }
    if (blackInI && whiteInA) return '双方同时入营，判白方胜';
    if (winner === BLACK) return '黑子抵达 I 列（白方大本营）';
    return '白子抵达 A 列（黑方大本营）';
  }

  function describe(mv, events, mover) {
    var who = mover === BLACK ? '黑' : '白';
    var main = who + ' · ' + (mv.type === 'add'
      ? ('投放 ' + PPQ.label(mv.to))
      : ('移动 ' + PPQ.label(mv.from) + '→' + PPQ.label(mv.to)));
    var parts = [], k = 0;
    while (k < events.length) {
      var ev = events[k];
      if (ev.t !== 'bump') { k++; continue; }
      if (ev.sim > 1) {
        // 同一波次有多枚棋子到达同一格：引擎把这一组连续输出（先黑后白，白子最后落下）
        var grp = [ev];
        k++;
        while (k < events.length && events[k].t === 'bump' && events[k].sim > 1 && events[k].w === ev.w && events[k].to === ev.to) { grp.push(events[k]); k++; }
        var froms = [], hasB = false, hasW = false;
        for (var g = 0; g < grp.length; g++) {
          froms.push((grp[g].stone === BLACK ? '黑' : '白') + '子 ' + PPQ.label(grp[g].from));
          if (grp[g].stone === BLACK) hasB = true; else hasW = true;
        }
        var txt = froms.join('、') + ' 同时到达 ' + PPQ.label(ev.to) + '，' + (hasB && hasW ? '白子覆盖黑子' : '同色只留一枚')
          + (grp[0].captured ? '（吃原' + (grp[0].captured === BLACK ? '黑' : '白') + '子）' : '');
        parts.push(txt);
      } else {
        var s = ev.stone === BLACK ? '黑' : '白';
        if (ev.off) parts.push(s + '子 ' + PPQ.label(ev.from) + ' 出局');
        else parts.push(s + '子 ' + PPQ.label(ev.from) + '→' + PPQ.label(ev.to) + (ev.captured ? '（吃' + (ev.captured === BLACK ? '黑' : '白') + '子）' : ''));
        k++;
      }
    }
    var btxt = '';
    if (parts.length) btxt = parts.length > 3 ? parts.slice(0, 3).join('；') + ' 等 ' + parts.length + ' 次' : parts.join('；');
    return { main: main, bump: btxt };
  }

  /* ---------- 渲染 ---------- */

  function render() {
    var g = S.game, b = g.board;
    var i;
    for (i = 0; i < N * N; i++) {
      var el = sqEls[i], v = b[i];
      el.classList.toggle('b', v === BLACK);
      el.classList.toggle('w', v === WHITE);
      el.classList.remove('sel', 'target', 'danger', 'danger-add', 'addable', 'movable', 'last-from', 'last-to', 'win');
    }
    var over = !!g.winner;
    var interactive = !over && !S.busy && (S.mode === 'pvp' || g.turn === S.humanColor);

    if (S.lastMove) {
      if (S.lastMove.type === 'move') sqEls[S.lastMove.from].classList.add('last-from');
      sqEls[S.lastMove.to].classList.add('last-to');
    }

    if (interactive) {
      var turn = g.turn, hc = PPQ.homeCol(turn);
      // 先算选中棋子的可走目标：这些格子哪怕在己方大本营里，点击也按“走子”处理，
      // 其危险标记由走子判定给出，不能沿用“投放”的危险标记
      var targets = null;
      if (S.selection >= 0) {
        targets = {};
        var sr = Math.floor(S.selection / N), sc = S.selection % N;
        for (var k2 = 0; k2 < 4; k2++) {
          var tr = sr + PPQ.DIRS[k2][0], tc = sc + PPQ.DIRS[k2][1];
          if (tr >= 0 && tr < N && tc >= 0 && tc < N && b[tr * N + tc] === EMPTY) targets[tr * N + tc] = true;
        }
      }
      for (var r = 0; r < N; r++) {
        var hi = r * N + hc;
        if (b[hi] === EMPTY) {
          sqEls[hi].classList.add('addable');
          if (!(targets && targets[hi]) && wouldLose({ type: 'add', to: hi })) sqEls[hi].classList.add('danger-add');
        }
      }
      for (var p = 0; p < N * N; p++) {
        if (b[p] !== turn) continue;
        var pr = Math.floor(p / N), pc = p % N;
        for (var k = 0; k < 4; k++) {
          var nr = pr + PPQ.DIRS[k][0], nc = pc + PPQ.DIRS[k][1];
          if (nr >= 0 && nr < N && nc >= 0 && nc < N && b[nr * N + nc] === EMPTY) { sqEls[p].classList.add('movable'); break; }
        }
      }
      if (S.selection >= 0) {
        sqEls[S.selection].classList.add('sel');
        for (var ti in targets) {
          var tix = +ti;
          var mv = { type: 'move', from: S.selection, to: tix };
          sqEls[tix].classList.add('target');
          if (wouldLose(mv)) sqEls[tix].classList.add('danger');
        }
      }
    }

    if (g.winner === BLACK || g.winner === WHITE) {
      var gc = g.winner === BLACK ? 8 : 0;
      for (var rr = 0; rr < N; rr++) {
        var wi = rr * N + gc;
        if (b[wi] === g.winner) sqEls[wi].classList.add('win');
      }
    }

    renderStatus();
    renderHint();
    renderLog();
    updateButtons();
  }

  function renderStatus() {
    var g = S.game, html;
    if (g.winner) {
      if (g.winner === DRAW) {
        html = '<span class="dot draw"></span><span>和棋</span><span class="turn-sub">三次重复局面</span>';
      } else {
        html = '<span class="dot ' + (g.winner === BLACK ? 'black' : 'white') + '"></span><span>' + (g.winner === BLACK ? '黑方' : '白方') + '获胜</span>';
        if (S.mode === 'pve') html += '<span class="turn-sub">' + (g.winner === S.humanColor ? '你赢了' : '电脑获胜') + '</span>';
      }
    } else {
      html = '<span class="dot ' + (g.turn === BLACK ? 'black' : 'white') + '"></span><span>' + (g.turn === BLACK ? '黑方' : '白方') + '行棋</span>';
      if (S.mode === 'pve') {
        html += '<span class="turn-sub">' + (g.turn === S.humanColor ? ('轮到你 · 你执' + (S.humanColor === BLACK ? '黑' : '白')) : (S.thinking ? '电脑思考中…' : '电脑')) + '</span>';
      } else {
        html += '<span class="turn-sub">双人同机</span>';
      }
    }
    $('turnIndicator').innerHTML = html;
    $('plyCount').textContent = g.winner ? ('共 ' + g.plies + ' 手') : (g.plies ? ('第 ' + g.plies + ' 手') : '尚未落子');
  }

  function renderHint() {
    var g = S.game, txt;
    if (g.winner) {
      txt = '对局结束：' + (S.endReason || '三次重复局面，判和') + '。点击「新对局」再来一局。';
    } else if (S.thinking) {
      txt = '电脑正在思考…';
    } else if (S.busy) {
      txt = '行棋中…';
    } else if (S.mode === 'pve' && g.turn !== S.humanColor) {
      txt = '';
    } else if (S.selection >= 0) {
      txt = '已选中 ' + PPQ.label(S.selection) + '：点击高亮空格移动；红圈「!」会让对方立即获胜。';
    } else {
      var hc = g.turn === BLACK ? 'A' : 'I';
      txt = '点击己方棋子选中并移动；或点击 ' + hc + ' 列（己方大本营）里的空格（「＋」）直接投放新子，红圈「!」表示在该格投放会让对方立即获胜。';
    }
    $('hint').textContent = txt;
  }

  function renderLog() {
    var ol = $('moveLog'), html = '';
    for (var i = 0; i < S.history.length; i++) {
      var d = S.history[i].desc;
      if (!d) continue;
      html += '<li><span class="mv-main">' + d.main + '</span>' + (d.bump ? '<span class="mv-bumps">' + d.bump + '</span>' : '') + '</li>';
    }
    if (!html) html = '<li class="empty">尚未落子，黑方先走。</li>';
    ol.innerHTML = html;
    ol.scrollTop = ol.scrollHeight;
  }

  function updateButtons() {
    $('btnUndo').disabled = S.busy || S.history.length === 0;
  }

  function updateControls() {
    setSeg('segMode', S.mode);
    setSeg('segColor', S.humanColor === BLACK ? 'black' : 'white');
    setSeg('segLevel', String(S.level));
    $('fieldColor').classList.toggle('hidden', S.mode !== 'pve');
    $('fieldLevel').classList.toggle('hidden', S.mode !== 'pve');
  }

  function setSeg(id, v) {
    var btns = $(id).querySelectorAll('button');
    for (var i = 0; i < btns.length; i++) btns[i].classList.toggle('on', btns[i].dataset.v === v);
  }

  /* ---------- 动画 ---------- */

  function sleep(ms) { return new Promise(function (res) { setTimeout(res, ms); }); }

  function centerOf(i) {
    var r = sqEls[i].getBoundingClientRect();
    var f = fxLayer.getBoundingClientRect();
    return { x: r.left - f.left + r.width / 2, y: r.top - f.top + r.height / 2, size: r.width };
  }

  function setStone(i, v) {
    var el = sqEls[i];
    el.classList.toggle('b', v === BLACK);
    el.classList.toggle('w', v === WHITE);
  }

  function makeFlyer(stone, c) {
    var d = document.createElement('div');
    d.className = 'flyer ' + (stone === BLACK ? 'b' : 'w');
    d.style.width = c.size + 'px';
    d.style.height = c.size + 'px';
    d.style.transform = 'translate(' + (c.x - c.size / 2) + 'px,' + (c.y - c.size / 2) + 'px)';
    fxLayer.appendChild(d);
    return d;
  }

  function burstAt(c) {
    var d = document.createElement('div');
    d.className = 'burst';
    d.style.width = c.size + 'px';
    d.style.height = c.size + 'px';
    d.style.left = (c.x - c.size / 2) + 'px';
    d.style.top = (c.y - c.size / 2) + 'px';
    fxLayer.appendChild(d);
    setTimeout(function () { if (d.parentNode) fxLayer.removeChild(d); }, 320);
  }

  function runAnimation(events) {
    if (!S.anim || !events.length) return Promise.resolve();
    return new Promise(function (resolve) {
      var k = 0;
      var cA = centerOf(PPQ.idx(4, 4)), cB = centerOf(PPQ.idx(4, 5));
      var pitch = cB.x - cA.x; // 相邻格中心距
      function next() {
        if (k >= events.length) { resolve(); return; }
        var ev = events[k++];
        var dur = events.length > 5 ? 95 : 160;
        if (ev.t === 'add') {
          setStone(ev.to, ev.stone);
          var el = sqEls[ev.to];
          el.classList.add('pop');
          setTimeout(function () { el.classList.remove('pop'); next(); }, dur + 40);
        } else if (ev.t === 'step') {
          var c0 = centerOf(ev.from), c1 = centerOf(ev.to);
          setStone(ev.from, EMPTY);
          var f1 = makeFlyer(ev.stone, c0);
          void f1.offsetWidth;
          f1.style.transform = 'translate(' + (c1.x - c1.size / 2) + 'px,' + (c1.y - c1.size / 2) + 'px)';
          setTimeout(function () {
            if (f1.parentNode) fxLayer.removeChild(f1);
            setStone(ev.to, ev.stone);
            var tel = sqEls[ev.to];
            tel.classList.add('land');
            setTimeout(function () { tel.classList.remove('land'); }, 200);
            next();
          }, dur);
        } else if (ev.t === 'bump') {
          var s0 = centerOf(ev.from);
          setStone(ev.from, EMPTY);
          var f2 = makeFlyer(ev.stone, s0);
          void f2.offsetWidth;
          if (ev.off) {
            var tx = s0.x + ev.dc * 3.1 * pitch, ty = s0.y + ev.dr * 3.1 * pitch;
            f2.style.transform = 'translate(' + (tx - s0.size / 2) + 'px,' + (ty - s0.size / 2) + 'px)';
            f2.style.opacity = '0';
            setTimeout(function () { if (f2.parentNode) fxLayer.removeChild(f2); next(); }, dur);
          } else {
            var s2 = centerOf(ev.to);
            f2.style.transform = 'translate(' + (s2.x - s2.size / 2) + 'px,' + (s2.y - s2.size / 2) + 'px)';
            setTimeout(function () {
              if (f2.parentNode) fxLayer.removeChild(f2);
              setStone(ev.to, ev.stone);
              if (ev.captured) burstAt(s2);
              next();
            }, dur);
          }
        } else {
          next();
        }
      }
      next();
    });
  }

  /* ---------- 对局流程 ---------- */

  function hideBanner() { banner.hidden = true; }

  function showBanner() {
    var g = S.game, w = g.winner;
    $('bannerDot').className = 'banner-dot ' + (w === DRAW ? 'draw' : (w === BLACK ? 'black' : 'white'));
    $('bannerTitle').textContent = w === DRAW ? '和棋' : (w === BLACK ? '黑方获胜' : '白方获胜');
    var sub = S.endReason || '';
    if (S.mode === 'pve' && w !== DRAW) sub = (w === S.humanColor ? '你赢了！' : '电脑获胜。') + ' ' + sub;
    $('bannerSub').textContent = sub;
    banner.hidden = false;
  }

  function newGame() {
    S.aiToken++;
    S.game = PPQ.newGame();
    S.history = [];
    S.rep = {};
    S.rep[PPQ.keyOf(S.game)] = 1;
    S.selection = -1;
    S.busy = false;
    S.thinking = false;
    S.lastMove = null;
    S.endReason = '';
    hideBanner();
    render();
    updateControls();
    maybeAI();
  }

  function onSquare(i) {
    var g = S.game, b = g.board, turn = g.turn;
    if (S.busy || g.winner) return;
    if (S.mode === 'pve' && turn !== S.humanColor) return;

    if (S.selection >= 0 && S.selection !== i) {
      var mv = { type: 'move', from: S.selection, to: i };
      if (b[i] === EMPTY && PPQ.isLegal(g, mv)) { S.selection = -1; commitMove(mv); return; }
    }
    if (b[i] === turn) {
      S.selection = (S.selection === i) ? -1 : i;
      render();
      return;
    }
    if (b[i] === EMPTY && PPQ.isHome(i, turn)) {
      S.selection = -1;
      commitMove({ type: 'add', to: i });
      return;
    }
    if (S.selection >= 0) {
      S.selection = -1;
      render();
    }
  }

  function commitMove(mv) {
    if (S.busy || S.game.winner) return;
    var before = S.game;
    var res = PPQ.applyMove(before, mv, { events: true });
    var ns = res.state, events = res.events;
    var mover = before.turn;
    S.busy = true;
    S.selection = -1;

    S.endReason = '';
    if (!ns.winner && PPQ.legalMoves(ns).length === 0) {
      ns.winner = mover;
      S.endReason = (mover === BLACK ? '白' : '黑') + '方无子可动，判负';
    }
    var key = PPQ.keyOf(ns);
    var cnt = (S.rep[key] || 0) + 1;
    S.rep[key] = cnt;
    if (!ns.winner && cnt >= 3) {
      ns.winner = DRAW;
      S.endReason = '同一局面第三次出现，判和';
    }
    if (ns.winner && !S.endReason) S.endReason = winReason(ns.board, ns.winner);

    var entry = { state: before, move: mv, key: key, desc: describe(mv, events, mover) };
    render(); // busy=true：清掉提示标记，棋盘仍是落子前

    runAnimation(events).then(function () {
      S.game = ns;
      S.history.push(entry);
      S.lastMove = mv;
      S.busy = false;
      render();
      if (ns.winner) showBanner();
      else maybeAI();
    });
  }

  function maybeAI() {
    if (S.mode !== 'pve' || S.game.winner) return;
    if (S.game.turn === S.humanColor) return;
    var token = ++S.aiToken;
    S.busy = true;
    S.thinking = true;
    render();
    setTimeout(function () {
      if (token !== S.aiToken || S.game.winner || S.mode !== 'pve' || S.game.turn === S.humanColor) return;
      var mv = null;
      try { mv = AI.chooseMove(S.game, S.level, { rep: S.rep }); } catch (err) { console.error(err); }
      if (token !== S.aiToken) return;
      S.thinking = false;
      S.busy = false;
      if (!mv || !PPQ.isLegal(S.game, mv)) {
        var st = S.game;
        S.history.push({ state: st, move: null, key: null, desc: { main: (st.turn === BLACK ? '黑' : '白') + ' · 无子可动，判负', bump: '' } });
        S.game = { board: st.board.slice(), turn: st.turn, winner: 3 - st.turn, plies: st.plies };
        S.endReason = (st.turn === BLACK ? '黑' : '白') + '方无子可动，判负';
        render();
        showBanner();
        return;
      }
      commitMove(mv);
    }, 240);
  }

  function popOne() {
    var h = S.history.pop();
    if (!h) return;
    if (h.key && S.rep[h.key] > 0) S.rep[h.key]--;
    S.game = h.state;
    S.lastMove = S.history.length ? S.history[S.history.length - 1].move : null;
    S.endReason = '';
  }

  function undo() {
    if (S.busy || !S.history.length) return;
    S.aiToken++;
    popOne();
    if (S.mode === 'pve') {
      while (S.history.length && S.game.turn !== S.humanColor) popOne();
    }
    S.selection = -1;
    hideBanner();
    render();
    if (S.mode === 'pve' && !S.game.winner && S.game.turn !== S.humanColor) maybeAI();
  }

  /* ---------- 事件绑定 ---------- */

  boardEl.addEventListener('click', function (ev) {
    var el = ev.target;
    while (el && el !== boardEl && !(el.classList && el.classList.contains('sq'))) el = el.parentNode;
    if (!el || el === boardEl) return;
    onSquare(+el.dataset.i);
  });

  $('btnNew').addEventListener('click', function () { newGame(); });
  $('btnUndo').addEventListener('click', function () { undo(); });
  $('bannerAgain').addEventListener('click', function () { newGame(); });
  $('bannerClose').addEventListener('click', function () { hideBanner(); });

  var rulesDialog = $('rulesDialog');
  $('btnRules').addEventListener('click', function () {
    if (rulesDialog.showModal) rulesDialog.showModal(); else rulesDialog.setAttribute('open', '');
  });
  rulesDialog.addEventListener('click', function (ev) {
    if (ev.target === rulesDialog) rulesDialog.close();
  });

  $('segMode').addEventListener('click', function (ev) {
    var btn = ev.target.closest ? ev.target.closest('button[data-v]') : null;
    if (!btn || btn.dataset.v === S.mode) return;
    S.mode = btn.dataset.v;
    newGame();
  });
  $('segColor').addEventListener('click', function (ev) {
    var btn = ev.target.closest ? ev.target.closest('button[data-v]') : null;
    if (!btn) return;
    var c = btn.dataset.v === 'black' ? BLACK : WHITE;
    if (c === S.humanColor) return;
    S.humanColor = c;
    newGame();
  });
  $('segLevel').addEventListener('click', function (ev) {
    var btn = ev.target.closest ? ev.target.closest('button[data-v]') : null;
    if (!btn) return;
    S.level = +btn.dataset.v;
    updateControls();
    render();
  });

  /* ---------- 启动 ---------- */

  buildBoard();
  updateControls();
  newGame();

  // 供自动化测试 / 控制台调试
  window.__ppq = {
    S: S,
    onSquare: onSquare,
    commitMove: commitMove,
    newGame: newGame,
    undo: undo,
    maybeAI: maybeAI,
    sqEls: sqEls,
    render: render
  };
})();
