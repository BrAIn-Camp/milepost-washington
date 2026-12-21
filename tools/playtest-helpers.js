// Play-test helpers, loaded by hand on the local preview only. Not part of the published page.
window.__errs = [];
window.addEventListener('error', e => __errs.push(e.message + ' @' + e.lineno));
window.addEventListener('unhandledrejection', e => __errs.push('rej ' + (e.reason && (e.reason.stack || e.reason.message))));
{
  const M = __milepost;
  const rnd = n => Math.floor(Math.random() * n);
  window.__sleep = ms => new Promise(r => setTimeout(r, ms));
  window.__toClient = pt => {
    const svg = document.querySelector('#map svg.map');
    const [x, y] = M.proj(pt);
    const p = svg.createSVGPoint(); p.x = x; p.y = y;
    const q = p.matrixTransform(svg.getScreenCTM());
    return [q.x, q.y];
  };
  window.__clickAt = (cx, cy) => document.querySelector('#map svg.map').dispatchEvent(new MouseEvent('click', { clientX: cx, clientY: cy, bubbles: true }));
  window.__clickMap = onRoad => {
    const svg = document.querySelector('#map svg.map');
    const r = svg.getBoundingClientRect();
    if (onRoad) {
      const roads = [...svg.querySelectorAll('path.road:not(.minor)')].filter(p => p.style.display !== 'none');
      for (let i = 0; i < 60; i++) {
        const p = roads[rnd(roads.length)];
        const pt = p.getPointAtLength(Math.random() * p.getTotalLength()).matrixTransform(svg.getScreenCTM());
        if (pt.x > r.left + 20 && pt.x < r.right - 20 && pt.y > r.top + 20 && pt.y < r.bottom - 20) return __clickAt(pt.x, pt.y);
      }
    }
    __clickAt(r.left + r.width * (0.1 + 0.8 * Math.random()), r.top + r.height * (0.1 + 0.8 * Math.random()));
  };
  window.__types = {};
  window.__back = () => document.querySelectorAll('#panel .sign.big').forEach(b => { if (/Back to the map/.test(b.textContent)) b.click(); });
  // Plays one session with random answers. stopAt: stop on the feedback of the first question matching it.
  window.__play = async (o = {}) => {
    const seen = [], panel = document.querySelector('#panel');
    let idle = 0, fresh = true;
    for (let n = 0; n < 1200; n++) {
      await __sleep(8);
      const eyebrow = panel.querySelector('.eyebrow span')?.textContent || '';
      if (/Session done/.test(eyebrow)) return seen;
      const title = panel.querySelector('h2')?.textContent || '';
      const note = () => { if (!fresh) return; fresh = false; const k = eyebrow.split(' · ')[1] || eyebrow; __types[k] = (__types[k] || 0) + 1; seen.push(k + ' | ' + title); };
      const next = panel.querySelector('.feedback:not([hidden]) .sign.big.ghosty');
      if (next) {
        if (fresh && /Got it/.test(next.textContent)) { note(); if (o.stopAt && o.stopAt.test(seen[seen.length - 1])) return seen; }
        if (o.stopAt && !fresh && o.stopAt.test(seen[seen.length - 1] || '')) return seen;
        next.click(); idle = 0; fresh = true; continue;
      }
      const choice = [...panel.querySelectorAll('.choices .sign:not(:disabled)')];
      if (choice.length) { note(); choice[rnd(choice.length)].click(); continue; }
      const chips = [...panel.querySelectorAll('.chips .chip')];
      if (chips.length) { chips[rnd(chips.length)].click(); idle = 0; continue; }
      const check = panel.querySelector('.sign.purple:not(:disabled)');
      if (check) { note(); check.click(); continue; }
      const wedges = [...document.querySelectorAll('#map .wedge:not(.is-locked)')];
      if (wedges.length) { note(); wedges[rnd(wedges.length)].dispatchEvent(new MouseEvent('click', { bubbles: true })); continue; }
      if (document.querySelector('#map svg.is-clickable')) { note(); __clickMap(/^(Click|Tap) on/.test(title)); continue; }
      if (++idle > 200) { seen.push('STUCK: ' + eyebrow + ' | ' + title); return seen; }
    }
    seen.push('LOOP LIMIT');
    return seen;
  };
  window.__start = () => {
    const b = [...document.querySelectorAll('#panel .sign.big')].find(x => /session|round/i.test(x.textContent));
    if (b) b.click();
    return !!b;
  };
  // Jump to a chapter with everything before it learned.
  window.__seed = (ci, extra = {}) => {
    const t = Math.floor((Date.now() - new Date().getTimezoneOffset() * 60000) / 86400000);
    const st = { v: 1, cards: {}, intro: [], ch: ci, passed: {}, days: [t - 1], sessions: ci * 8, updatedAt: Date.now(), resetAt: 0 };
    M.CHAPTERS.slice(0, ci).forEach(c => {
      st.passed[c.id] = true;
      for (const u of c.units) { st.intro.push(u); if (u[0] !== 'i') st.cards[u] = { box: 4, due: t + 6, t: {}, at: Date.now() }; }
    });
    Object.assign(st, extra);
    localStorage.setItem('milepost-wa-v1', JSON.stringify(st));
    M.reload();
  };
  // Play sessions until every step of the current chapter has been met.
  window.__chapter = async () => {
    const out = { sessions: 0, stuck: [] }, c = M.CHAPTERS[M.state().ch];
    for (let i = 0; i < 40; i++) {
      if (c.units.every(u => M.state().intro.includes(u))) break;
      if (!__start()) { out.stuck.push('no start button'); break; }
      const seen = await __play();
      out.sessions++;
      out.stuck.push(...seen.filter(x => /STUCK|LOOP/.test(x)));
      __back();
      await __sleep(10);
    }
    out.left = c.units.filter(u => !M.state().intro.includes(u));
    return out;
  };
  // Take the current chapter's test, placing every pin on (or well off) its real spot.
  window.__boss = async (good = true) => {
    const st = M.state(), c = M.CHAPTERS[st.ch];
    for (const u of c.units) if (st.cards[u]) st.cards[u].box = 3;
    localStorage.setItem('milepost-wa-v1', JSON.stringify(st));
    M.reload();
    await __sleep(20);
    const b = [...document.querySelectorAll('#panel .sign.big')].find(x => /chapter test/i.test(x.textContent));
    if (!b) return 'no test button';
    b.click();
    await __sleep(30);
    const name = id => M.P[id].map || M.P[id].name;
    for (let i = 0; i < 30; i++) {
      const chip = document.querySelector('#panel .chips .chip.is-on');
      if (!chip) break;
      const id = c.boss.find(x => name(x) === chip.textContent);
      if (!id) return 'no id for ' + chip.textContent;
      const [cx, cy] = __toClient(M.G[id]);
      __clickAt(cx + (good ? 3 : 90), cy + (good ? -3 : 70));
      await __sleep(10);
    }
    const check = document.querySelector('#panel .sign.purple.big');
    if (!check || check.disabled) return 'check disabled';
    check.click();
    await __sleep(30);
    return document.querySelector('#panel h2').textContent + ' / ' + document.querySelector('#panel .sub').textContent;
  };
}
