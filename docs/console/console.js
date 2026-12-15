// Shared UI for the standalone comparison and the four independent study shells.
(() => {
  "use strict";
  const root = document.getElementById("math-miner-732");
  const views = Array.from(root.querySelectorAll("[data-design]"));
  const label = { done: "已通过", running: "检查中", ready: "可分配", blocked: "等待依赖" };
  const symbol = { done: "check", running: "pulse", ready: "diamond", blocked: "lock" };
  const modeName = { depth: "长链优先", plan: "计划顺序" };
  const q = new MMReplay(MMCase, window.openai?.widgetState?.privateContent?.replay);
  const total = q.tasks.length;
  const pad = n => String(n).padStart(2, "0");
  const seconds = ms => (ms / 1000).toFixed(1) + " s";
  const percent = () => Math.round(q.done.length * 100 / total);
  const progress = job => Math.floor((1 - job.left / q.get(job.id).ms) * 100);
  const text = str => String(str).replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;");
  const join = (arr, fn) => arr.map(fn).join("");
  const palette = status => `mm-${status}`;
  const nodeNumber = id => `<span class="mm-id">${pad(id)}</span>`;
  const paths = {
    check: "M5 12l4 4L19 6",
    pulse: "M2 12h5l3-8 4 16 3-8h5",
    diamond: "M12 3l9 9-9 9-9-9z",
    lock: "M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3M12 15v2",
    arrow: "M4 12h16m-6-6 6 6-6 6",
    right: "M9 6l6 6-6 6", left: "M15 6l-6 6 6 6",
    chevron: "M6 9l6 6 6-6",
    reset: "M3 4v6h6M3.5 10a8.5 8.5 0 1 1 .8 6",
    auto: "M13 2 4 14h7l-1 8 10-13h-8z",
    step: "M5 5l10 7-10 7zM19 5v14",
    chip: "M5 5h14v14H5zM9 9h6v6H9zM9 2v3m6-3v3m4 4h3m-3 6h3M9 19v3m6-3v3M2 9h3m-3 6h3",
    plus: "M5 12h14M12 5v14",
    fork: "M8 7v9M16 8c0 5-8 2-8 8M8 3a2 2 0 1 1 0 4 2 2 0 1 1 0-4M16 4a2 2 0 1 1 0 4 2 2 0 1 1 0-4M8 16a2 2 0 1 1 0 4 2 2 0 1 1 0-4",
    graph: "M8 12H4m4 0c6 0 2-7 8-7m-8 7c6 0 2 7 8 7M2 10h4v4H2zM16 3h5v4h-5zM16 17h5v4h-5z",
    clock: "M12 3a9 9 0 1 0 .01 0M12 7v5l3 2",
    book: "M3 4c4-1 7 0 9 2 2-2 5-3 9-2v15c-4-1-7 0-9 2-2-2-5-3-9-2zM12 6v15",
    queue: "M3 5h2m4 0h12M3 12h2m4 0h12M3 19h2m4 0h12",
    file: "M6 3h8l5 5v13H6zM14 3v6h5M9 13h6m-6 4h4",
    close: "M6 6l12 12M6 18 18 6",
    stop: "M5 5h14v14H5z",
    filter: "M4 6h16m-13 6h10m-7 6h4",
    stack: "M3 7l9-5 9 5-9 5zM3 12l9 5 9-5M3 17l9 5 9-5",
    more: "M4 12h.1m7.9 0h.1m7.9 0h.1",
    goal: "M12 2l3 7 7 3-7 3-3 7-3-7-7-3 7-3z",
    tray: "M3 12l3-8h12l3 8v7H3zM3 12h6l1 3h4l1-3h6",
    grip: "M9 5h.1M9 12h.1M9 19h.1M15 5h.1M15 12h.1M15 19h.1",
    play: "M7 5v14l12-7z",
  };
  function icon(name, n = 16) {
    return `<svg width="${n}" height="${n}" viewBox="0 0 24 24" class="mm-icon" aria-hidden="true"><path d="${paths[name]}" fill="none" stroke="currentColor" stroke-width="${name === "grip" ? 3 : 1.8}" stroke-linecap="round" stroke-linejoin="round"/></svg>`;
  }
  function brand() {
    return `<div class="mm-brand"><svg class="mm-logo" aria-hidden="true" viewBox="0 0 36 32">
      <path fill="currentColor" d="M0 27 13 4h6L6 27zM10 27 23 4h6L16 27z"/>
      <path fill="currentColor" d="m20 27 8-14 8 14h-6l-2-4-2 4Z"/></svg>Math Miner</div>`;
  }
  function btn(action, content, classes = "", opts = {}) {
    const { disabled = false, a11y = "", pressed, more = "" } = opts;
    return `<button type="button" class="mm-button cursor-interaction ${classes}" data-act="${action}"${disabled ? " disabled" : ""}${a11y ? ` aria-label="${text(a11y)}"` : ""}${pressed !== undefined ? ` aria-pressed="${pressed}"` : ""} ${more}>${content}</button>`;
  }
  function badge(status) {
    return `<span class="mm-status ${palette(status)}">${icon(symbol[status], 13)}${label[status]}</span>`;
  }
  function meter(pct, cls = "", description = "证明进度") {
    return `<div class="mm-meter ${cls}" role="progressbar" aria-label="${description}" aria-valuenow="${pct}" aria-valuemin="0" aria-valuemax="100"><i style="width:${pct}%"></i></div>`;
  }
  const defaults = () => ({
    filter: "pending", page: 0, boardPage: {}, paperPage: 0, detail: false,
    target: q.free()[0], notice: "", route: routeOf(q.selected),
  });
  let ui = defaults();
  const ready = () => q.list("ready");
  const running = () => q.list("running");
  const complete = () => q.done.length === total;
  const allowFill = () => ready().length && q.free().length;
  const count = () => `<b>${q.done.length}</b><span> / ${total}</span>`;
  function modeSelect() {
    return `<label class="mm-select mm-order">${icon("filter", 15)}<select aria-label="自动分配顺序" data-change="order">${join(Object.keys(modeName), k =>
      `<option value="${k}" ${q.order === k ? "selected" : ""}>${modeName[k]}</option>`)}</select>${icon("chevron", 13)}</label>`;
  }
  function controls() {
    return `<div class="mm-controls"><span class="mm-demo"><i></i>调度演练</span>
      ${btn("reset", icon("reset", 16) + "<span>重置</span>", "mm-quiet mm-reset", { a11y: "重置演练" })}
      ${btn("step", icon("step", 15) + (complete() ? "演练完成" : "推进一步"), "mm-step", { disabled: !running().length })}</div>`;
  }
  function autoBtn(short = false) {
    return btn("fill", icon("auto", 15) + (short ? "自动分配" : "一键分配"),
      "mm-primary mm-fill", { disabled: !allowFill(), a11y: `按${modeName[q.order]}分配至空闲槽` });
  }
  function header(title) {
    return `<div class="mm-top"><div class="mm-row mm-product">${brand()}<i class="mm-divider"></i><span class="mm-breadcrumb">${title}</span></div>${controls()}</div>`;
  }
  function footer() {
    const info = ui.notice || (complete() ? "全部任务已演练完成" : "归档已通过整案验收 · 演练不写入真实队列");
    return `<div class="mm-footer"><span class="mm-message">${icon("pulse", 15)}${text(info)}</span>
      <span class="mm-tech">Lean 4.30.0 <i></i> ${MMCase.targets} 个验收目标</span></div>`;
  }
  function taskLink(id, numberOnly = false) {
    const t = q.get(id);
    const status = q.status(id);
    return btn("pick:" + id, icon(symbol[status], 12) + (numberOnly ? pad(id) : t.name),
      `mm-link ${palette(status)}`, { a11y: `查看 ${t.name}，${label[status]}` });
  }
  function refs(id, follow = false) {
    const list = follow ? q.next(id) : q.get(id).deps;
    return `<div class="mm-refs"><span>${follow ? "下游" : "前置"}</span><div>${list.length ?
      join(list, n => taskLink(n)) : `<small>${follow ? "最终目标" : "无前置任务"}</small>`}</div></div>`;
  }
  function assignment(id) {
    const status = q.status(id);
    if (status === "done") return `<div class="mm-info mm-done">${icon("check")}本轮已通过</div>`;
    if (status === "blocked") {
      const next = q.blockers(id)[0];
      const verb = q.status(next.id) === "ready" ? "先分配" : "查看进度";
      return btn("pick:" + next.id, `${verb} · ${next.name}${icon("arrow", 14)}`, "mm-next");
    }
    if (status === "running") return btn("release:" + id, icon("stop", 14) + `释放 W${pad(q.slotOf(id) + 1)}`, "mm-release");
    const free = q.free();
    if (!free.length) return `<div class="mm-info">${icon("clock")}工作槽已满</div>`;
    return `<div class="mm-assignment"><label class="mm-select mm-choose">${icon("chip", 15)}
      <select aria-label="分配至空闲槽" data-change="target">${join(free, i =>
        `<option value="${i}" ${i === ui.target ? "selected" : ""}>W${pad(i + 1)}</option>`)}</select>${icon("chevron", 13)}</label>
      ${btn("assign:" + id, "分配任务" + icon("arrow", 15), "mm-primary", { a11y: `分配${q.get(id).name}至 W${pad(ui.target + 1)}` })}</div>`;
  }
  function guidance(t, state) {
    let message;
    if (state === "ready") {
      const rank = ready().findIndex(item => item.id === t.id) + 1;
      message = `${modeName[q.order]} · 派发顺位 ${rank} / ${ready().length}`;
    } else if (state === "running") {
      const job = q.slots[q.slotOf(t.id)];
      message = `W${pad(q.slotOf(t.id) + 1)} · 还需 ${seconds(job.left)}`;
    } else if (state === "blocked") {
      message = `${q.needed(t.id).length} 个前置任务尚未通过`;
    }
    return message ? `<div class="mm-guidance">${icon(state === "blocked" ? "lock" : "fork", 14)}${message}</div>` : "";
  }
  function inspector(compact = false) {
    const t = q.get(q.selected);
    const state = q.status(t.id);
    const claim = t.claims.at(-1);
    return `<div class="mm-inspector"><div class="mm-row mm-apart">
      <span class="mm-kicker">任务 ${pad(t.id)}</span>${badge(state)}</div>
      <div><h3>${t.name}</h3><div class="mm-code">${text(claim.name)}</div></div>
      ${compact ? "" : `<p class="mm-statement">${text(claim.statement)}</p>`}
      <div class="mm-pairs"><div>历史耗时<b>${seconds(t.ms)}</b></div><div>最长链<b>${t.depth} 步</b></div>${compact ? "" : `<div>预计代码<b>${t.lines} 行</b></div>`}</div>
      <div class="mm-deps">${refs(t.id)}${refs(t.id, true)}</div>
      ${compact ? "" : guidance(t, state)}${assignment(t.id)}</div>`;
  }
  function slot(i, slim = false) {
    const job = q.slots[i];
    const name = "W" + pad(i + 1);
    const state = job ? "mm-running" : "mm-idle";
    const selected = !!(i === ui.target && ready().length);
    const t = job && q.get(job.id);
    const pct = job && progress(job);
    const headline = `<span class="mm-wn">${icon("chip", 15)}${name}</span>`;
    const body = job ? `<strong>${t.name}</strong><span class="mm-slot-pct">${pct}%</span>` :
      `<strong>空闲</strong><span class="mm-add">${icon(selected ? "check" : "plus", 14)}</span>`;
    return btn(job ? "pick:" + t.id : "slot:" + i,
      `${headline}<span class="mm-slot-body">${body}</span>${job && !slim ? meter(pct, "", name + " 演练进度") : ""}`,
      `mm-slot ${state} ${selected ? "mm-chosen" : ""}`,
      { disabled: !job && !ready().length, more: job ? "" : `data-drop="${i}"`,
        a11y: job ? `${name} 正在检查${t.name}，进度 ${pct}%` : `选择空闲工作槽 ${name}` });
  }


  // Layout is keyed to the reviewed #732 plan, in proportions of the actual
  // graph area. HTML buttons keep every vertex operable at normal font size.
  const { points, captioned } = MM732Layout;
  function neighborhood() {
    const t = q.get(q.selected);
    const related = (ids, fallback) => `<div class="mm-neighbors">
      ${ids.length ? join(ids, id => taskLink(id)) : `<small>${fallback}</small>`}</div>`;
    return `<div class="mm-neighborhood">
      ${related(t.deps, "无前置任务")}
      ${icon("chevron", 18)}
      <label class="mm-select mm-jump ${palette(q.status(t.id))}">${icon(symbol[q.status(t.id)])}
        <select aria-label="查看任务依赖" data-change="jump">${join(q.tasks, task =>
          `<option value="${task.id}" ${task.id === t.id ? "selected" : ""}>${pad(task.id)} · ${task.name}</option>`)}</select>
        ${icon("chevron", 15)}</label>
      ${icon("chevron", 18)}
      ${related(q.next(t.id), "最终目标")}
    </div>`;
  }

  function graph() {
    const edges = join(q.tasks, t => join(t.deps, from => {
      const [x, y] = points[from - 1], [a, b] = points[t.id - 1];
      const m = (a + x) / 2;
      const hot = from === q.selected || t.id === q.selected;
      const state = q.status(from);
      return `<path class="${palette(state)} ${hot ? "mm-hot" : ""}" d="M${x},${y} C${m},${y} ${m},${b} ${a},${b}" fill="none" vector-effect="non-scaling-stroke"/>`;
    }));
    return `<div class="mm-graph" role="group" aria-label="从左至右的证明依赖图，22 个可选任务">
      <svg class="mm-edges" viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">${edges}</svg>
      ${join(q.tasks, t => {
        const [x, y] = points[t.id - 1];
        const s = q.status(t.id);
        const show = captioned.includes(t.id) ? "mm-captioned" : "";
        return btn("pick:" + t.id,
          `<i>${icon(symbol[s], s === "done" ? 12 : 14)}</i><span>${t.name}</span>`,
          `mm-dot ${palette(s)} ${show} ${t.id === 22 ? "mm-end" : ""}`,
          { a11y: `${pad(t.id)} ${t.name}，${label[s]}`, pressed: q.selected === t.id,
            more: `style="left:${x}%;top:${y}%"` });
      })}</div>${neighborhood()}`;
  }

  function constellation() {
    return `${header("Erdős #732")}
      <div class="mm-orbit">
        <div class="mm-sky">
          <div class="mm-map-head">
            <div><span class="mm-eyebrow">精确首项常数</span><h2>证明依赖图</h2></div>
            <div class="mm-sky-progress"><div class="mm-row mm-apart"><span>${count()} 已通过</span>
              <strong>${percent()}%</strong></div>${meter(percent())}</div>
          </div>
          ${graph()}
          <div class="mm-legend">${join(["done","running","ready","blocked"], s =>
            `<span class="${palette(s)}">${icon(symbol[s], 14)}${label[s]} <b>${q.list(s).length}</b></span>`)}</div>
        </div>
        ${inspector()}
      </div>
      <div class="mm-dock">
        <div class="mm-row mm-apart mm-dock-head"><h3>工作槽 <small>${q.free().length} 个空闲</small></h3>
          <div class="mm-row">${modeSelect()}${autoBtn()}</div></div>
        <div class="mm-slots">${join(q.slots, (_, i) => slot(i))}</div>
      </div>${footer()}`;
  }

  function pager(page, pages, command, name) {
    if (pages < 2) return "";
    return `<div class="mm-pager">${btn(command + ":" + (page - 1), icon("left", 14), "mm-quiet",
      { a11y: name + "上一页", disabled: page === 0 })}
      <span>${page + 1} / ${pages}</span>
      ${btn(command + ":" + (page + 1), icon("right", 14), "mm-quiet",
        { a11y: name + "下一页", disabled: page + 1 >= pages })}</div>`;
  }

  function taskRow(t) {
    const s = q.status(t.id);
    const last = s === "running" ? "W" + pad(q.slotOf(t.id) + 1) :
      s === "blocked" ? "缺 " + q.needed(t.id).length + " 项" : s === "ready" ? "待分配" : "完成";
    return btn("pick:" + t.id, `${nodeNumber(t.id)}<strong>${t.name}</strong>
      ${badge(s)}<span class="mm-num mm-depth">${t.depth} 步</span>
      <span class="mm-num mm-cost">${seconds(t.ms)}</span><span class="mm-location">${last}</span>${icon("right", 14)}`,
      "mm-task-row", { pressed: q.selected === t.id });
  }
  function ledger() {
    const filters = { pending: "未完成", ready: "可分配", running: "检查中", blocked: "等待", done: "已通过" };
    const rows = type => type === "pending" ? [...ready(), ...running(), ...q.list("blocked")] : q.list(type);
    const tasks = rows(ui.filter);
    const n = 7;
    const pages = Math.ceil(tasks.length / n);
    const page = Math.max(0, Math.min(ui.page, pages - 1));
    return `${header("挖矿控制台")}
      <div class="mm-ledger-main">
        <div class="mm-row mm-apart mm-ledger-hero">
          <div class="mm-project"><div class="mm-project-icon">${icon("stack", 23)}</div>
          <div><h2>Erdős #732</h2><p>块相容列表计数 · 精确首项常数</p></div></div>
          <div class="mm-ledger-progress">
            <div class="mm-row mm-apart"><span>证明进度　${count()}</span><strong>${percent()}%</strong></div>
            <div class="mm-ruler" role="img" aria-label="已通过 ${q.done.length} 个任务，共 ${total} 个">${join(q.tasks, (_, i) => `<i class="${i < q.done.length ? "mm-inked" : ""}"></i>`)}</div>
          </div>
        </div>
        <div class="mm-ledger-layout">
          <div class="mm-queue">
            <div class="mm-row mm-apart mm-queue-title"><h3>任务队列</h3><div class="mm-row">${modeSelect()}${autoBtn()}</div></div>
            <div class="mm-tabs">${join(Object.entries(filters), ([k, v]) =>
              btn("filter:" + k, `${v} <span>${rows(k).length}</span>`, "mm-quiet", { pressed: ui.filter === k }))}</div>
            <div class="mm-grid-head"><span>#</span><span>证明任务</span><span>状态</span>
              <span class="mm-depth">最长链</span><span class="mm-cost">历史耗时</span><span class="mm-location">分配</span><span></span></div>
            <div class="mm-table-body">${join(tasks.slice(page * n, (page + 1) * n), taskRow) ||
              `<div class="mm-empty">${icon("tray", 23)}暂无${filters[ui.filter]}任务</div>`}</div>
            <div class="mm-row mm-apart mm-table-foot">共 ${tasks.length} 个任务 ${pager(page, pages, "page", "队列")}</div>
          </div>
          <div class="mm-rail">
            <div class="mm-workers"><div class="mm-row mm-apart"><h3>工作槽</h3><small>${q.free().length} 个空闲</small></div>
              <div class="mm-slots">${join(q.slots, (_, i) => slot(i, true))}</div>
            </div>
            ${inspector(true)}
          </div>
        </div>
      </div>${footer()}`;
  }


  // Reading order follows the two independent arguments and their shared end.
  function routeOf(id) {
    return [7, 8, 13, 15, 17, 19].includes(id) ? "lower" :
      [9, 22].includes(id) ? "common" : "upper";
  }
  const chapters = { upper: "上界", lower: "下界", common: "合成" };
  const inChapter = route => q.tasks.filter(t => routeOf(t.id) === route);
  function folioDiagram() {
    // A Fano plane with the three medians and the circle through the midpoints.
    const dots = [[118,13],[33,160],[203,160],[75.5,86.5],[160.5,86.5],[118,160],[118,111]];
    return `<svg class="mm-plate" viewBox="0 0 236 182" role="img" aria-label="七点射影平面示意图">
      <g stroke="currentColor" stroke-width=".65" fill="none" opacity=".46">
        <circle cx="118" cy="111" r="98" stroke-dasharray="2 3"/>
        <path d="M118 1v179M1 111h234M9 160h218M12 172 217 54M224 172 19 54" stroke-dasharray="3 3"/>
        ${join(Array.from({length: 13}), (_, i) => `<path d="M${40 + i * 6} 160l${115 - i * 5.5} -${66 - i * 3.14}"/>`)}
      </g>
      <path stroke="currentColor" stroke-width="1.35" fill="none" d="M118 13 33 160h170ZM33 160l127.5-73.5M203 160 75.5 86.5M118 13v147"/>
      <circle class="mm-circle" cx="118" cy="111" r="49" stroke-width="1.6" fill="none"/>
      ${join(dots, ([x,y]) => `<circle cx="${x}" cy="${y}" r="3.7" fill="currentColor"/>`)}</svg>`;
  }

  function folio() {
    const t = q.get(q.selected), state = q.status(t.id);
    const list = inChapter(ui.route);
    const size = 6, page = Math.min(ui.paperPage, Math.ceil(list.length / size) - 1);
    const claim = t.claims.at(-1);
    return `${header("证明手札")}
      <div class="mm-paper">
        <div class="mm-frontispiece">
          <div class="mm-titling"><div class="mm-eyebrow">组合数学　 /　 块相容列表</div>
            <h2>Erdős <i>#732</i></h2>
            <p class="mm-expression" aria-label="当 n 趋于无穷时，log F(n) 除以根号 n 乘 log n，趋于二分之一">
            <span class="mm-limit">lim<sub>n → ∞</sub></span>
            <span class="mm-frac"><i>log F(n)</i><i>√n log n</i></span>
            <span>=</span><span class="mm-frac"><i>1</i><i>2</i></span></p>
          </div>${folioDiagram()}
          <div class="mm-page-progress">
            <div class="mm-row mm-apart"><span>全篇进度</span><span>${percent()}%</span></div>
            <div class="mm-count">${count()} <small>项通过</small></div>
            ${meter(percent())}
            <div class="mm-row mm-apart"><span>${ready().length} 项可分配</span><span>${q.free().length} 个空闲槽</span></div>
          </div>
        </div>
        <div class="mm-spread">
          <div class="mm-contents">
            <div class="mm-row mm-apart"><h3>证明目录</h3>${pager(page, Math.ceil(list.length / size), "paper", "目录")}</div>
            <div class="mm-tabs">${join(Object.entries(chapters), ([key, name]) =>
              btn("chapter:" + key, name + ` <span>${inChapter(key).length}</span>`, "mm-quiet", { pressed: ui.route === key }))}</div>
            <div class="mm-contents-list">${join(list.slice(page * size, page * size + size), item => {
              const s = q.status(item.id);
              return btn("pick:" + item.id, `${nodeNumber(item.id)}${item.name}<i></i>${icon(symbol[s], 14)}`,
                `mm-chapter-row ${palette(s)}`, { pressed: item.id === t.id, a11y: `${item.name}，${label[s]}` });
            })}</div>
          </div>
          <div class="mm-reading">
            <div class="mm-row mm-apart"><span class="mm-kicker">&#167; ${pad(t.id)}　/　${chapters[routeOf(t.id)]}</span>${badge(state)}</div>
            <h3>${t.name}</h3>
            <div class="mm-source-line">${text(claim.name)} · 第 ${claim.line} 行</div>
            <p class="mm-proposition">${text(claim.statement)}</p>
            <p class="mm-argument"><b>证法</b>${text(claim.argument)}</p>
            ${t.claims.length > 1 ? `<details><summary>同组另有 ${t.claims.length - 1} 条声明</summary>${join(t.claims.slice(0,-1), c =>
              `<p>${text(c.name)}　${text(c.statement)}${text(c.argument)}</p>`)}</details>` : ""}
            <div class="mm-notes">${refs(t.id)}${refs(t.id, true)}</div>
            <div class="mm-reading-end"><span>历史 ${seconds(t.ms)}　·　最长链 ${t.depth} 步</span>${assignment(t.id)}</div>
          </div>
        </div>
        <div class="mm-compositor"><div class="mm-row mm-small-slots">${icon("chip", 17)}
          ${join(q.slots, (job, i) => btn(job ? "pick:" + job.id : "slot:" + i,
            `W${pad(i + 1)}<span>${job ? q.get(job.id).name : "空闲"}</span>`, "mm-quiet mm-mini", {
              pressed: !job && ui.target === i, disabled: !job && !ready().length }))}</div>
          <div class="mm-row">${modeSelect()}${autoBtn()}</div>
        </div>
      </div>${footer()}`;
  }

  function gem() {
    return `<svg class="mm-gem" aria-hidden="true" viewBox="0 0 164 105">
      <g fill="currentColor" opacity=".6"><path d="M138 8l2 10 10 2-10 2-2 10-2-10-10-2 10-2zM12 47l2 7 7 2-7 2-2 7-2-7-7-2 7-2z"/>
        <circle cx="35" cy="20" r="2"/><circle cx="148" cy="73" r="2.5"/></g>
      <g transform="translate(3,-2) rotate(12,80,56)">
        <path fill="var(--gem-1)" d="m28 38 25-23h55l25 23-53 60z"/>
        <path fill="var(--gem-2)" d="M53 15 62 38H28zM108 15 97 38h36z"/>
        <path fill="var(--gem-3)" d="M28 38h34l18 60z"/>
        <path fill="var(--gem-4)" d="M97 38h36L80 98z"/>
        <path fill="var(--gem-5)" d="m62 38 18-23 17 23z"/>
        <path fill="var(--gem-6)" d="m62 38 18 60 17-60z"/>
        <path stroke="var(--gem-5)" stroke-linejoin="round" stroke-width=".8" d="M28 38h105M53 15l27 83 28-83" opacity=".72" fill="none"/>
      </g>
      <path stroke="currentColor" stroke-width="1.15" fill="none" d="M36 50C-14 91 54 90 116 59c51-25 46-43 1-29" opacity=".72"/>
      <path fill="var(--gem-5)" d="M49 19l3 13 13 3-13 3-3 13-3-13-13-3 13-3z"/></svg>`;
  }

  function boardCard(task) {
    const id = task.id, s = q.status(id), i = q.slotOf(id);
    const n = q.needed(id), job = q.slots[i];
    const extra = s === "running" ? `<span class="mm-assignee">W${pad(i + 1)}</span>${meter(progress(job), "", task.name + " 演练进度")}<span>${progress(job)}%</span>` :
      s === "blocked" ? `${icon("fork", 14)}<span>等待${q.get(n[0]).name}${n.length > 1 ? " 等" : ""}</span>` :
      s === "ready" ? `${icon("graph", 14)}${task.depth} 步<span class="mm-card-cta">分配 ${icon("arrow", 13)}</span>` :
      `${icon("check", 15)}${seconds(task.ms)}<span class="mm-card-cta">已通过</span>`;
    return btn("pick:" + id, `<span class="mm-card-line">
      <span class="mm-tag">${chapters[routeOf(id)]}</span>${nodeNumber(id)}${s === "ready" ? icon("grip", 14) : ""}</span>
      <strong>${task.name}</strong><span class="mm-card-line mm-card-foot">${extra}</span>`,
      `mm-ticket ${palette(s)}`, { a11y: `查看${task.name}，${label[s]}`, more: s === "ready" ? `draggable="true" data-drag="${id}"` : "" });
  }
  function column(status) {
    const items = q.list(status);
    const pages = Math.ceil(items.length / 3);
    const page = Math.max(0, Math.min(ui.boardPage[status] || 0, pages - 1));
    return `<div class="mm-column ${palette(status)}">
      <div class="mm-column-heading">${icon(symbol[status], 16)}<h3>${label[status]}</h3><span>${items.length}</span></div>
      ${join(items.slice(page * 3, page * 3 + 3), boardCard) || `<div class="mm-empty">${icon("tray", 22)}暂无任务</div>`}
      ${pager(page, pages, "board:" + status, label[status])}</div>`;
  }
  function prism() {
    return `${header("协作看板")}
      <div class="mm-prism-main">
        <div class="mm-board-head">
          <div><h2>Erdős #732</h2><div class="mm-board-sub">证明进度 <span>${count()}</span>${meter(percent())}<b>${percent()}%</b></div></div>
          ${gem()}<div class="mm-row mm-board-toolbar">${modeSelect()}${autoBtn()}</div>
        </div>
        <div class="mm-dropzone">
          <div class="mm-row">${icon("chip", 16)}<b>工作槽</b><span>${q.free().length} 个空闲</span></div>
          <div class="mm-slots">${join(q.slots, (_, i) => slot(i, true))}</div>
        </div>
        <div class="mm-board">
          ${join(["ready", "running", "blocked", "done"], column)}
        </div>
        ${ui.detail ? `<div class="mm-shade"><div class="mm-panel" role="dialog" aria-label="证明任务详情">
          <div class="mm-row mm-apart"><h3>任务详情</h3>${btn("close", icon("close", 19), "mm-quiet", { a11y: "关闭详情" })}</div>
          ${inspector()}</div></div>` : ""}
      </div>${footer()}`;
  }


  function revealPaper() {
    ui.route = routeOf(q.selected);
    ui.paperPage = Math.floor(inChapter(ui.route).findIndex(t => t.id === q.selected) / 6);
  }
  function choose(id) {
    if (!q.get(id)) return;
    q.selected = id;
    revealPaper();
  }
  function render() {
    if (!q.free().includes(ui.target)) ui.target = q.free()[0];
    const renderers = { graph: constellation, queue: ledger, notes: folio, board: prism };
    const active = document.activeElement;
    const focusView = active?.closest("[data-design]");
    const key = active?.dataset.act;
    const change = active?.dataset.change;
    for (const view of views) {
      view.innerHTML = `<div class="mm-surface">${renderers[view.dataset.design]()}</div>`;
      if (view.dataset.design === "board" && ui.detail) {
        for (const element of view.querySelectorAll(".mm-top, .mm-board-head, .mm-board, .mm-dropzone")) element.inert = true;
      }
    }
    if (focusView) {
      let toFocus;
      if (change) toFocus = focusView.querySelector(`[data-change="${change}"]`);
      if (key) toFocus = focusView.querySelector(`[data-act="${key}"]:not(:disabled)`);
      if (focusView.dataset.design === "board" && ui.detail && !toFocus?.closest(".mm-panel")) {
        toFocus = focusView.querySelector('[data-act="close"]');
      }
      if (!toFocus || toFocus.closest("[inert]")) {
        toFocus = focusView.querySelector(`[data-act="pick:${q.selected}"]`) ||
          focusView.querySelector('[data-act="step"]:not(:disabled)') || focusView.querySelector('[data-act="reset"]');
      }
      toFocus?.focus({ preventScroll: true });
    }
    root.querySelector(".mm-live").textContent = ui.notice || `${q.get(q.selected).name}，${label[q.status(q.selected)]}`;
  }

  function save() {
    window.openai?.setWidgetState?.({
      modelContent: { case: MMCase.case, simulation: true, completed: q.done.length,
        selected: q.get(q.selected).name, order: q.order },
      privateContent: { replay: q.snapshot() },
    })?.catch(() => {});
  }

  function dispatch(command, design) {
    const [action, raw, extra] = command.split(":");
    const id = Number(raw);
    ui.notice = "";
    if (design !== "board") ui.detail = false;
    switch (action) {
      case "reset":
        q.reset(); ui = defaults(); revealPaper();
        break;
      case "pick":
        choose(id);
        ui.detail = design === "board";
        break;
      case "slot":
        if (!q.free().includes(id) || !ready().length) return;
        ui.target = id;
        if (q.status(q.selected) !== "ready") choose(ready()[0].id);
        ui.detail = design === "board";
        ui.notice = `已选 W${pad(id + 1)} · 可分配${q.get(q.selected).name}`;
        break;
      case "assign": {
        const index = extra === undefined ? ui.target : Number(extra);
        if (!q.assign(id, index)) return;
        ui.notice = `${q.get(id).name} → W${pad(index + 1)} · 已开始演练`;
        choose(id);
        ui.detail = false;
        break;
      }
      case "release":
        if (!q.release(id)) return;
        choose(id);
        ui.notice = `${q.get(id).name}已回到可分配队列`;
        ui.detail = false;
        break;
      case "fill": {
        const ids = q.fill();
        if (!ids.length) return;
        choose(ids[0]);
        ui.notice = modeName[q.order] + " · " + ids.map(n => q.get(n).name + " → W" + pad(1 + q.slotOf(n))).join("，");
        ui.detail = false;
        break;
      }
      case "step": {
        const previous = new Set(ready().map(t => t.id));
        const finished = q.advance();
        if (!finished.length) return;
        const unlocked = ready().filter(t => !previous.has(t.id));
        choose(unlocked[0]?.id || ready()[0]?.id || running()[0]?.id || finished[0]);
        const result = finished.map(n => q.get(n).name).join("、") + "通过";
        ui.notice = complete() ? "演练完成 · 22 项通过，未执行新的 Lean 验收" :
          result + (unlocked.length ? " · 解锁" + unlocked.map(t => t.name).join("、") : " · 工作槽已释放");
        ui.detail = false;
        if (complete()) { ui.filter = "done"; ui.page = 0; }
        break;
      }
      case "filter":
        ui.filter = raw; ui.page = 0;
        break;
      case "page": ui.page = id; break;
      case "chapter": {
        const tasks = inChapter(raw);
        choose(tasks.find(t => q.status(t.id) === "ready")?.id ||
          tasks.find(t => q.status(t.id) !== "done")?.id || tasks[0].id);
        break;
      }
      case "paper": choose(inChapter(ui.route)[id * 6].id); break;
      case "board": ui.boardPage[raw] = Number(extra); break;
      case "close": ui.detail = false; break;
      default: return;
    }
    render();
    save();
  }

  root.addEventListener("click", e => {
    const trigger = e.target.closest("[data-act]");
    const canvas = trigger?.closest(".mm-prism-main");
    if (canvas && !trigger.closest(".mm-panel")) {
      const r = canvas.getBoundingClientRect();
      const y = trigger.getBoundingClientRect().top - r.top;
      canvas.closest(".mm-view").style.setProperty("--mm-panel-y", Math.max(0, y - 160) + "px");
    }
    if (trigger && !trigger.disabled) dispatch(trigger.dataset.act, trigger.closest("[data-design]").dataset.design);
    if (e.target.classList.contains("mm-shade")) dispatch("close", "board");
  });
  root.addEventListener("keydown", e => {
    if (e.key === "Escape" && ui.detail) dispatch("close", "board");
  });
  root.addEventListener("change", e => {
    const { value, dataset } = e.target;
    if (dataset.change === "target" && q.free().includes(Number(value))) ui.target = Number(value);
    else if (dataset.change === "order" && Object.hasOwn(modeName, value)) {
      q.order = value;
      ui.notice = value === "depth" ? "优先最长下游链，并列按计划顺序" : "按计划编号从小到大分配就绪任务";
      ui.page = 0;
    } else if (dataset.change === "jump" && q.get(Number(value))) {
      choose(Number(value));
      ui.notice = "";
    } else return;
    render();
    save();
  });
  let dragging;
  root.addEventListener("dragstart", e => {
    const card = e.target.closest("[data-drag]");
    if (!card) return;
    dragging = Number(card.dataset.drag);
    e.dataTransfer.setData("text/plain", card.dataset.drag);
    e.dataTransfer.effectAllowed = "move";
    root.classList.add("mm-dragging");
  });
  function endDrag() {
    dragging = undefined;
    root.classList.remove("mm-dragging");
    root.querySelectorAll(".mm-over").forEach(el => el.classList.remove("mm-over"));
  }
  root.addEventListener("dragover", e => {
    const target = e.target.closest("[data-drop]");
    if (dragging && target && !target.disabled) {
      e.preventDefault();
      target.classList.add("mm-over");
    }
  });
  root.addEventListener("dragleave", e => e.target.closest("[data-drop]")?.classList.remove("mm-over"));
  root.addEventListener("dragend", endDrag);
  root.addEventListener("drop", e => {
    const target = e.target.closest("[data-drop]");
    if (!dragging || !target) return;
    e.preventDefault();
    dispatch(`assign:${dragging}:${target.dataset.drop}`, "board");
    endDrag();
  });
  window.addEventListener("openai:set_globals", e => {
    const globals = e.detail?.globals;
    if (!globals || !Object.hasOwn(globals, "widgetState")) return;
    const replay = globals.widgetState?.privateContent?.replay;
    if (replay && JSON.stringify(replay) === JSON.stringify(q.snapshot())) return;
    q.reset();
    if (replay) q.restore(replay);
    ui = defaults();
    revealPaper();
    render();
  });
  revealPaper();
  render();
})();
