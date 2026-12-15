(() => {
  "use strict";
  const $ = selector => document.querySelector(selector);
  const page = $("#page"), dialog = $("#panel");
  const { Plan, key } = MMRoadmap;
  const esc = value => String(value ?? "").replaceAll("&","&amp;").replaceAll("<","&lt;")
    .replaceAll(">","&gt;").replaceAll('"',"&quot;").replaceAll("'","&#39;");
  const map = (items, fn) => items.map(fn).join("");
  const pad = n => String(n).padStart(2,"0");
  const shorten = (s,n) => s.length > n ? s.slice(0,n).trimEnd() + "…" : s;
  const draft = id => id?.startsWith("goal-");
  const feature = "erdos-732-sharp";
  const exact = "Sharp732.exact_constant";
  const attached = !!$('meta[name="math-miner-run"]');
  const ui = { node:0, mode:"graph", query:"", search:"", live:null, offline:false, runGoal:"", runningView:attached };
  const symbols = {
    book:"M3 5q4-2 9 1 5-3 9-1v14q-4-2-9 1-5-3-9-1zM12 6v14",
    arrow:"M4 12h15m-6-6 6 6-6 6", go:"M9 6l6 6-6 6",
    down:"M6 9l6 6 6-6", up:"M6 15l6-6 6 6",
    check:"M5 12l4 4L19 6", seal:"M12 3a9 9 0 1 0 .01 0M8 12l3 3 5-6",
    aim:"M12 3a9 9 0 1 0 .01 0M12 8a4 4 0 1 0 .01 0M12 2v4m0 12v4M2 12h4m12 0h4",
    graph:"M2 10h4v4H2zM18 3h4v4h-4zM18 17h4v4h-4zM6 12c8 0 4-7 12-7M6 12c8 0 4 7 12 7",
    bars:"M3 5h2m4 0h12M3 12h2m4 0h12M3 19h2m4 0h12",
    file:"M5 3h9l5 5v13H5zM14 3v6h5M8 13h7m-7 4h5",
    close:"M6 6l12 12M6 18 18 6",
    edit:"M4 16 16 4l4 4L8 20l-5 1zM13 7l4 4",
    bin:"M3 6h18M9 6V3h6v3M5 6l1 15h12l1-15M10 10v7m4-7v7",
    download:"M12 3v12M7 10l5 5 5-5M4 15v5h16v-5",
    upload:"M12 15V3M7 8l5-5 5 5M4 15v5h16v-5",
    code:"M8 6l-6 6 6 6M16 6l6 6-6 6M14 4l-4 16",
    search:"M10 3a7 7 0 1 0 .01 0M15 15l6 6",
    spark:"M10 3c0 6-2 8-8 8 6 0 8 2 8 9 0-7 2-9 8-9-6 0-8-2-8-8zM19 2v5m-2.5-2.5h5",
    play:"M7 4v16l12-8z",
    pause:"M8 4v16m8-16v16",
    links:"M10 13a4 4 0 0 0 6 .4l4-4a4 4 0 0 0-5.7-5.7L12 6M14 11a4 4 0 0 0-6-.4l-4 4a4 4 0 0 0 5.7 5.7L12 18",
    lock:"M5 10h14v10H5zM8 10V7a4 4 0 0 1 8 0v3M12 14v2",
    timeline:"M2 12h5l3-8 4 16 3-8h5", diamond:"M12 3 3 12l9 9 9-9z",
    add:"M12 4v16M4 12h16", copy:"M8 8h12v13H8zM4 16V3h11",
  };
  function icon(name,size=16) {
    return `<svg width="${size}" height="${size}" viewBox="0 0 24 24" aria-hidden="true"><path d="${symbols[name]}" stroke="currentColor" stroke-width="1.75" fill="none" stroke-linecap="round" stroke-linejoin="round"/></svg>`;
  }
  function button(action, content, extra = "", attrs = "") {
    return `<button type="button" data-do="${esc(action)}" class="${extra}" ${attrs}>${content}</button>`;
  }
  function tool(action, glyph, label, disabled=false) {
    return button(action,icon(glyph),"tool",`aria-label="${esc(label)}" title="${esc(label)}" ${disabled?"disabled":""}`);
  }
  const statusMap = {
    verified:["已通过","check"], ready:["可领取","diamond"], claimed:["已领取","timeline"],
    blocked:["等待前置","lock"], gap:["待补证","edit"]
  };
  function badge(kind, label) {
    return `<span class="tag ${kind}">${icon(statusMap[kind][1],14)}${esc(label || statusMap[kind][0])}</span>`;
  }
  function splitTitle(title) {
    const parts = title.match(/^(Erdős #\d+)\s*[·：]\s*(.+)$/);
    return parts ? `<em>${esc(parts[1])}</em>${esc(parts[2])}` : esc(title);
  }

  let plan = new Plan(MMLibrary);
  let damaged = false;
  function warn(message) {
    const el = $("#storage-warning");
    el.hidden = !message; el.textContent = message;
  }
  try {
    const raw = localStorage.getItem(key);
    if (raw !== null) plan = new Plan(MMLibrary, JSON.parse(raw));
  } catch (error) {
    damaged = error.name !== "SecurityError";
    warn(damaged ? "无法读取之前的计划。已保留原始记录，本次改动请先导出备份。" :
      "此浏览器未开放本地存储。本次改动请在关闭页面前导出备份。");
  }
  function persist() {
    if (damaged) return;
    try {
      localStorage.setItem(key, JSON.stringify(plan.snapshot()));
      warn("");
    } catch {
      warn("未能保存到浏览器。请在离开前到「定理计划」导出备份。");
    }
  }
  let noticeTimer;
  function notify(message) {
    const toast = $("#toast");
    clearTimeout(noticeTimer);
    toast.textContent = message;
    toast.hidden = false;
    noticeTimer = setTimeout(() => { toast.hidden = true; }, 3200);
  }
  const states = new Map();
  MMLibrary.forEach(record => {
    for (const block of record.blocks) {
      block.state = "verified";
      for (const claim of block.claims) {
        if (claim.signature !== undefined) states.set(record.id + "/" + claim.name,{block, claim});
      }
    }
  });
  const live = () => ui.runningView && ui.live;
  const record = () => live() || plan.archive(plan.focus);
  const status = b => b.gaps?.length && b.state === "blocked" ? "gap" : b.state;
  function lookup(data,name) {
    const reuse=data.reused?.find(c=>c.name===name);
    if (reuse) return {claim:reuse,block:null};
    if (data === ui.live) {
      for (const block of data.blocks) {
        const claim = block.claims.find(c=> c.name === name);
        if (claim) return {block,claim};
      }
    }
    return states.get(data.id + "/" + name);
  }
  function current() {
    const data = record();
    if (!data) return plan.goal(plan.focus);
    const {block, claim} = lookup(data, live() ? ui.runGoal : plan.target);
    const title = data.id !== feature ? data.title : claim.name === exact ?
      "Erdős #732 · 块相容列表计数的精确首项常数" : "Erdős #732 · " + block.name;
    return {id:data.id, title, statement:claim.statement, block, claim};
  }
  function selectBlock(data) {
    const active = live() && (data.blocks.find(b=>b.state==="claimed") || data.blocks[data.recommended-1]);
    return data.blocks[ui.node - 1] || active || current().block || data.blocks[0];
  }
  function queued() {
    if (!live()) return plan.pending();
    return plan.order.map(id => plan.goal(id));
  }
  function goalLabel(g) {
    return draft(g.id) ? "自建定理" : g.number ? "Erdős Problems 原题" : "项目延伸";
  }
  function external(url, text) {
    return `<a href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(text)}<span aria-hidden="true">↗</span></a>`;
  }
  function sources(g) {
    if (g.number) return `<div class="sources flex wrap">
      ${external(MMErdos.url(g.number),"Erdős Problems #"+g.number)}
      ${external(g.reading[1],g.reading[0])}</div>`;
    if (g.related) return `<div class="sources flex wrap">${external(MMErdos.url(g.related),"相关原题 #"+g.related)}<small>这是项目延伸目标</small></div>`;
    const n=MMErdos.problemNumber(g.source||"");
    if (n) return `<div class="sources flex wrap">${external(MMErdos.url(n),"Erdős Problems #"+n)}</div>`;
    if (/^https?:\/\/\S+$/i.test(g.source)) {
      try {
        const link=new URL(g.source);
        if (!link.username && !link.password) return `<div class="sources flex wrap">${external(link.href,link.hostname)}</div>`;
      } catch { /* Keep malformed links as plain source text. */ }
    }
    return "";
  }
  function heading(text,glyph) {
    return `<span class="caps">${icon(glyph,16)}${text}</span>`;
  }
  function switcher(data) {
    if (data.targets.length < 2) return "";
    return button("targets",icon("bars",15) + `全部目标 · ${data.targets.length}` + icon("down",13), "subtle pick-target");
  }
  function formula(name) {
    if (name === "erdos-607") return `<div class="small-equation eq607"><span><i>G</i>(<i>n</i>) ≤ exp(<i>C</i>√<i>n</i>)</span></div>`;
    if (name === exact) return `<div class="formula" role="img" aria-label="当 n 趋于无穷时，log F(n) 除以根号 n 乘 log n，极限等于二分之一">
      <span class="lim">lim<small>n → ∞</small></span><span class="fraction"><span>log <i>F</i>(<i>n</i>)</span>
      <span>√<i>n</i> log <i>n</i></span></span><span>=</span><span class="fraction half"><span>1</span><span>2</span></span>
      </div>`;
    if (name === "suggested-733") return `<div class="small-equation">
       <span>log <i>f</i>(<i>n</i>) / √<i>n</i> → <i>L</i></span> <b>⇔</b>
       <span>log <i>B</i>(<i>k</i>², <i>k</i>) / <i>k</i> → <i>L</i></span></div>`;
    return "";
  }
  function proofHead(data,g) {
    const focus = data?.id === feature && g.claim.name === exact;
    const attachedRun = !!live();
    const passed = data?.blocks.filter(t=>t.state === "verified").length;
    let verdict;
    if (!data) verdict=badge("gap",g.steps.length ? "蓝图草稿" : "待拆分");
    else if (!attachedRun) verdict=badge("verified","已整案验收");
    else if (!g.block) verdict=badge("verified","已核对复用声明");
    else verdict=badge(status(g.block), g.block.state === "verified" ? "目标块已通过" : "");
    const label = data ? (attachedRun ? "当前运行" : "当前定理") : "当前证明目标";
    const body = focus ? `<p class="definition">在 <i>n</i> 个点上，每个块至少含两个点，每对不同点恰好同属一个块。把块的大小从大到小排列，记不同列表的数量为 <i>F</i>(<i>n</i>)。证明下列极限，其中 log 为自然对数。</p>${formula(exact)}` :
      `<p class="statement">${esc(g.statement)}</p>${!data ? formula(g.id) : ""}`;
    return `<article class="hero tile">
      <div class="flex between"><div class="flex wrap">${heading(label,"aim")}${verdict}</div>
      ${data ? switcher(data) : draft(g.id) ? button("edit:"+g.id,icon("edit")+"编辑","subtle") : ""}</div>
      <h1>${splitTitle(g.title)}</h1>
      ${data?.context && !focus ? `<p class="theorem-context">${esc(data.context)}</p>` : ""}
      ${body}
      <div class="hero-meta">
       ${data ? `${button("claim",icon("code",16)+`<code>${esc(g.claim.name)}</code>`+icon("go",13),"lean-link")}
        ${data.blocks.length ? `<div class="meter-label"><div class="meter" role="progressbar" aria-label="任务块通过进度" aria-valuemin="0" aria-valuemax="${data.blocks.length}" aria-valuenow="${passed}"><i style="width:${passed * 100/data.blocks.length}%"></i></div>
        <b>${passed} / ${data.blocks.length}</b> 块通过</div>` : "<small>无需派发任务</small>"}` :
        `<span class="draft-note">${icon("file")}尚未运行 Lean</span>${button("zip:"+g.id,icon("download")+"导出证明蓝图","subtle")}`}
      </div></article>`;
  }

  function nextCard() {
    const goal = queued()[0];
    const recommended = !draft(goal.id);
    return `<aside class="tile next">
      <div class="flex between wrap"><div class="flex wrap">${heading("下一条定理","spark")}<small class="goal-kind">${goal.number ? "文献已证 · 本地待证" : goalLabel(goal)}</small></div>
        <a href="#plan">全部计划 ${icon("go",13)}</a></div>
      <h2>${splitTitle(goal.title)}</h2>
      ${goal.number===607 ? `<p class="next-text">记录平面上 n 个点确定的每条直线所含的点数，再去重。证明对充分大的 n，不同集合的总数 G(n) 满足</p>${formula(goal.id)}` :
        goal.id==="suggested-733" ? `<p class="next-text">用平方点数上的稠密列表刻画全直线列表的增长。对任意实数 <i>L</i>，证明</p>${formula(goal.id)}` :
        `<p class="next-text">${esc(goal.summary || shorten(goal.statement,140))}</p>${formula(goal.id)}`}
      ${recommended ? `<p class="reason"><b>为什么先做</b>${esc(goal.why)}</p>` :
        `<p class="reason"><b>计划顺位 01</b>${goal.steps.length ? `已列出 ${goal.steps.length} 个待证子目标。` : "下一步先核对条件并拆分证明。"}</p>`}
      <div class="flex next-actions">
        ${button("start:"+goal.id,"设为当前"+icon("arrow"),"accent")}
        ${button("detail:"+goal.id,"完整命题","secondary")}
        ${goal.number ? external(MMErdos.url(goal.number),"原题") : ""}
      </div>
    </aside>`;
  }


  function is732(data) {
    return data.id === feature && data.blocks.length === MM732Layout.points.length;
  }
  const following = (data,node) => data.blocks.filter(b=>b.deps.includes(node.id));
  function starMap(data,selected) {
    const handDrawn=is732(data);
    const layout=handDrawn ? MM732Layout : layeredLayout(data.blocks);
    const { points, captioned } = layout;
    const edges = map(data.blocks,b => map(b.deps,from=>{
      let [x,y] = points[from-1], path=`M${x} ${y}`;
      const via=layout.via?.(from,b.id) || [];
      for (const [a,c] of [...via,points[b.id-1]]) {
        const m=(x+a)/2;
        path+=` C${m} ${y} ${m} ${c} ${a} ${c}`;
        x=a; y=c;
      }
      const bright = selected.id === from || selected.id === b.id;
      return `<path class="${status(data.blocks[from-1])} ${bright?"near":""}"
        d="${path}" vector-effect="non-scaling-stroke"/>`;
    }));
    const bounds=handDrawn ? "" : `style="min-width:${layout.width}px;min-height:${layout.height}px"`;
    const stars=`<div class="sky" ${bounds} role="group" aria-label="从左到右排列的证明块及其依赖">
      <svg class="wires" viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">${edges}</svg>
      ${map(data.blocks,b=>{
        const [x,y]=points[b.id-1], state=status(b);
        const end=handDrawn ? b.id===22 : b.claims.some(c=>c.signature!==undefined);
        const cls = ["star",state,captioned.includes(b.id)?"named":"",end?"sink":""].join(" ");
        const mark=handDrawn ? icon(end && state==="verified" ? "aim" : statusMap[state][1], end?21:14) : pad(b.id);
        const label=esc(pad(b.id)+" · "+b.name+"，"+statusMap[state][0]);
        return button("node:"+b.id, `<i>${mark}</i><span>${esc(b.name)}</span>`, cls,
          `style="left:${x}%;top:${y}%" title="${label}" aria-label="${label}" aria-pressed="${b.id===selected.id}"`);
      })}
    </div>`;
    return handDrawn ? stars : `<div class="auto-scroll">${stars}</div>`;
  }
  function nodeLink(t) {
    return button("node:"+t.id,icon(statusMap[status(t)][1],13)+esc(t.name), "node-link "+status(t));
  }
  function neighborhood(data,node) {
    const before = node.deps.map(i=>data.blocks[i-1]), after = following(data,node);
    const group = (label, items) => `<div class="edge-group"><small>${label}</small>${items.length ? map(items,nodeLink) : "无"}</div>`;
    return `<div class="neighborhood">
      ${group("前置",before)}
      ${icon("down",20)}
      <label class="jump"><select data-change="node" aria-label="定位证明块">${map(data.blocks,b=>
        `<option value="${b.id}" ${node.id===b.id?"selected":""}>${pad(b.id)} · ${esc(b.name)}</option>`)}</select></label>
      ${icon("down",20)}
      ${group("下游",after)}
    </div>`;
  }
  function detailPane(data,node) {
    const children = following(data,node);
    const currentClaim = node.claims.find(c=> c.name === current().claim.name) || node.claims.at(-1);
    const refs = (title,items,empty) => `<div class="mini"><small>${title}</small><div class="flex wrap">${items.length ? map(items,nodeLink) : `<small>${empty}</small>`}</div></div>`;
    return `<aside class="node-panel">
      <div class="flex between"><small>证明块 ${pad(node.id)} / ${data.blocks.length}</small>${badge(status(node))}</div>
      <h3>${esc(node.name)}</h3>
      <code>${esc(currentClaim.name)}</code>
      <p class="node-intro">${esc(currentClaim.statement)}</p>
      ${node.worker && node.state==="claimed" ? `<p class="note">已由 ${esc(node.worker)} 领取</p>` : ""}
      ${node.gaps?.length ? `<p class="warn-text">待补证 · ${esc(node.gaps.join("，"))}</p>` : ""}
      <div class="local-links">${refs("前置",node.deps.map(i=>data.blocks[i-1]),"无前置任务")}
        ${refs("下游",children,"无后续任务")}</div>
      ${button("node-info",icon("book",16)+"查看证明思路"+icon("go",14),"secondary expand-node")}
    </aside>`;
  }
  function blockTable(data,node) {
    return `<div class="task-scroll" aria-label="证明任务列表">
      ${map(data.blocks,b=>button("node:"+b.id,
        `<small>${pad(b.id)}</small><span><strong>${esc(b.name)}</strong><span>${esc(shorten(b.claims.at(-1).statement,75))}</span></span>${badge(status(b))}`,
        "task",`aria-pressed="${b.id===node.id}"`))}</div>`;
  }
  function graphPanel(data) {
    if (!data.blocks.length) {
      const {claim} = current();
      return `<section class="tile blueprint"><h2>直接复用 <code>${esc(claim.reuse_from)}</code></h2>
        <p>${esc(claim.argument)}</p></section>`;
    }
    const node=selectBlock(data);
    const counts = Object.keys(statusMap).map(k=>[k,data.blocks.filter(t=>status(t)===k).length]).filter(p=>p[1]);
    return `<section class="tile graph-panel"><div class="map-zone">
      <div class="flex between map-header"><h2>证明依赖图</h2>
        <div class="switch">${map([["graph","图谱"],["bars","列表"]],([type,title])=>
          button("mode:"+type,icon(type,15)+title,"",`aria-pressed="${ui.mode===type}"`))}</div></div>
      ${ui.mode === "bars" ? blockTable(data,node) :
        `<div class="canvas full-map">${starMap(data,node)}${neighborhood(data,node)}</div>`}
      <div class="map-foot flex between wrap">
        <div class="flex wrap">${map(counts,([kind,n])=>`<span class="key ${kind}">${icon(statusMap[kind][1],14)}${statusMap[kind][0]} ${n}</span>`)}</div>
        ${live() && ui.live.recommended ? button("node:"+ui.live.recommended,
          "建议先做 · "+esc(data.blocks[ui.live.recommended-1].name)+icon("go",13),"tiny") :
          `<small>选中节点查看依赖与论证</small>`}
      </div>
    </div>${detailPane(data,node)}</section>`;
  }
  function stepsList(g) {
    const names = numbers => numbers.map(pad).join("、");
    return `<ol class="steps">${map(g.steps,(s,i)=>`<li><span>${pad(i+1)}</span>
      <div><p>${esc(s)}</p><small>${g.parents[i].length ? "依赖 "+names(g.parents[i]) : "可先核对"}</small></div></li>`)}</ol>
      <p class="join-steps">${icon("graph",15)}主命题由 ${names(MMRoadmap.conclusions(g.parents))} 合成</p>`;
  }
  function draftPanel(g) {
    return `<section class="tile blueprint">
      <div class="flex between wrap"><h2>证明蓝图</h2>
        ${draft(g.id) ? button("edit:"+g.id,icon("edit")+"编辑子目标","secondary") : badge("gap","待核对")}</div>
      <div class="draft-columns">
        <div><h3>下一步</h3>
          ${g.steps.length ? stepsList(g) :
          `<p>先写出要用到的引理，逐条核对假设和结论。可以从「编辑子目标」开始拆分。</p>`}
        </div>
        <div><h3>可参考的资料</h3>
          <p class="statement">${esc(g.why || g.source || "尚未记录来源。可以填写论文、页码或相关链接。")}</p>
          ${sources(g)}
          ${g.refs ? map(g.refs, ([id,name])=> button("ref:"+id+":"+name,icon("seal",15)+esc(name)+icon("go",13),"ref")) : ""}
          <p class="draft-foot">蓝图保留待补证标记。设为当前只调整证明计划，不会自动运行 Lean。</p></div>
      </div>
    </section>`;
  }
  function desk() {
    const g = current(), data = record();
    return `<div class="overview">${proofHead(data,g)}${nextCard()}</div>
      ${data ? graphPanel(data) : draftPanel(g)}`;
  }

  function proposalRow(g,index, length) {
    const id = g.id, focus = index === -1;
    return `<article class="plan-row tile ${focus?"in-progress":""}">
      <div class="order">${focus ? icon("aim",22):pad(index+1)}</div>
      <div class="plan-info">
        <div class="flex wrap">${focus || index===0 ? `<small>${focus ? "当前目标" : "下一条定理"}</small><small>·</small>` : ""}<small>${goalLabel(g)}</small>
        <small>·</small><small>${g.steps.length ? g.steps.length+" 个待证子目标" : "待拆分"}</small></div>
        <h3>${esc(g.title)}</h3>
        <p>${esc(g.summary || shorten(g.statement,180))}</p>
        <div class="flex wrap">
          ${button("detail:"+id,"完整命题"+icon("go",13),"tiny")}
          ${draft(id)?button("edit:"+id,icon("edit",14)+"编辑","flat"):""}
          ${button("zip:"+id,icon("download",14)+"导出蓝图","flat")}
          ${g.number ? button("defer:"+id,"移回选题库","flat") : ""}
          ${draft(id)?tool("remove:"+id,"bin","移除定理"):""}</div>
      </div>
      <div class="row-actions flex">
       ${focus ? '<a href="#desk">返回工作台</a>' :
         tool("raise:"+id,"up","提前一位",index===0) + tool("lower:"+id,"down","推后一位",index===length-1) +
         button("start:"+id,"设为当前","secondary")}
      </div>
    </article>`;
  }
  function planPage() {
    const entries=queued();
    return `<div class="section-bar">
      <div><h1>定理计划</h1><p>第一项是工作台的下一条建议。排序和自建定理保存在当前浏览器。</p></div>
      <div class="flex wrap">
        <a href="#discover">浏览 Erdős 选题 ${icon("go",14)}</a>
        ${button("backup",icon("download")+"备份计划","secondary")}
        ${button("restore",icon("upload")+"恢复备份","secondary")}
        <input id="import" type="file" accept=".json,application/json" hidden>
      </div>
    </div>
    ${!record() ? proposalRow(current(),-1) : ""}
    <div class="plan-rows">${map(entries,(g,i)=>proposalRow(g,i,entries.length))}</div>
    <div class="note plan-tip">手动切换目标时，原来的未完成定理会回到队尾。导出蓝图可得到 Math Miner 的 case.json 和 source.txt。</div>`;
  }

  function discoveryMatches() {
    const filter=ui.search.trim().toLocaleLowerCase();
    const number=MMErdos.problemNumber(filter);
    const list=MMErdos.cards.filter(g=>number ? number===g.number : !filter ||
      [g.title,g.statement,g.topic,g.match,g.why].join(" ").toLocaleLowerCase().includes(filter));
    if (!list.length) {
      if (!number) return '<p class="empty">未找到精选题。可以输入题号或粘贴完整的 Erdős Problems 题目链接。</p>';
      const local=MMLibrary.filter(r=>r.id==="erdos-"+number || r.id.startsWith("erdos-"+number+"-"));
      return `<div class="tile unknown"><h3>Erdős #${number}</h3>
        <p>${local.length ? `本地有 ${local.length} 份相关归档。添加前可先核对是不是同一条命题。` : "这道题不在本地精选中。可以先查看原题，再补充命题并保存。"}
        </p><div class="flex wrap">${external(MMErdos.url(number),"查看原题")}
        ${local.length ? button("lookup:"+number,"查本地归档","secondary") : ""}
        ${button("new-problem:"+number,icon("add")+"带入题号和链接","primary")}</div></div>`;
    }
    return `<div class="picks">${map(list,g=>{
      const focused=plan.focus===g.id && !live();
      const first=queued()[0].id===g.id;
      return `<article class="tile pick">
        <div class="flex between"><span class="match">${icon("spark",14)}${esc(g.match)}</span><small>${esc(g.topic)}</small></div>
        <h2>${splitTitle(g.title)}</h2>
        <p>${esc(g.statement)}</p>
        <p class="reason"><b>推荐理由</b>${esc(g.why)}</p>
        ${sources(g)}
        <div class="flex wrap pick-actions">
          ${focused ? '<a href="#desk">当前目标 · 返回工作台</a>' :
            first ? button("start:"+g.id,"设为当前"+icon("arrow",14),"accent") :
            button("prioritize:"+g.id,plan.order.includes(g.id) ? "提到下一条" : icon("add",15)+"加入下一条","primary")}
          ${button("detail:"+g.id,"证明拆分","secondary")}
          <small>${focused?"当前目标":first?"下一条定理":plan.order.includes(g.id)?"已入计划":"未入计划"}</small>
        </div>
      </article>`;
    })}</div>`;
  }
  function discoverPage() {
    return `<div class="section-bar">
      <div><h1>Erdős 选题库</h1><p>精选已有数学证明、尚未在本项目验收的原题。优先考虑能复用的引理。</p></div>
      <label class="search ep-search">${icon("search",18)}<input type="search" id="ep-query" aria-label="搜索选题或输入原题链接" placeholder="题号、关键词或原题链接" value="${esc(ui.search)}"></label>
      </div><div class="pick-info flex wrap"><small>离线精选 · ${MMErdos.checked} 核对</small>
      ${external("https://www.erdosproblems.com/","Erdős Problems")}
      ${external("https://github.com/teorth/erdosproblems","社区题目索引")}</div>
      <div id="picks">${discoveryMatches()}</div>`;
  }

  function archiveLinks(data) {
    const base = "../../verified/" + encodeURIComponent(data.id);
    return `<div class="archive-links flex wrap">
      <a href="${base}/Solution.lean" target="_blank" rel="noopener noreferrer">${icon("code",15)}Lean 成品</a>
      <a href="${base}/receipt.json" target="_blank" rel="noopener noreferrer">${icon("file",15)}验收回执</a>
    </div>`;
  }

  const resultCases = [
    ...MMLibrary.filter(data => data.id === feature),
    ...MMLibrary.filter(data => data.id !== feature),
  ];
  function resultMatches() {
    const search = ui.query.toLocaleLowerCase().trim();
    let caseCount = 0;
    let targetCount = 0;
    const cases = map(resultCases, data=>{
      const matchesCase = [data.title,data.id].some(value => value.toLocaleLowerCase().includes(search));
      const targets = data.targets.filter(name => matchesCase ||
        [name,lookup(data,name).claim.statement].some(value => value.toLocaleLowerCase().includes(search)));
      if (!targets.length) return "";
      caseCount++;
      targetCount += targets.length;
      return `<details class="tile archive-group" ${search || data.id === feature ? "open" : ""}>
        <summary><span>${icon("seal",18)}${esc(data.title)}</span><small>${targets.length} 项${icon("down",15)}</small></summary>
        ${archiveLinks(data)}
        ${map(targets,t=>{
          const {claim} = lookup(data,t);
          return button("ref:"+data.id+":"+t,`<span><span class="result-statement">${esc(claim.statement)}</span><code>${esc(t)}</code></span>`+icon("go"),"library-target");
        })}</details>`;
    });
    return {cases, summary:`${search ? "匹配 " : ""}${caseCount} 个案例 · ${targetCount} 项已验收定理`};
  }
  const noResults = '<p class="empty">没有匹配的定理，试试题号或 Lean 声明名。</p>';
  function resultsPage() {
    const {cases, summary} = resultMatches();
    return `<div class="section-bar">
      <div><h1>成果</h1><p id="result-count" role="status">${summary}</p></div>
      <label class="search">${icon("search",18)}<input type="search" id="query" aria-label="搜索成果" placeholder="题号、命题或 Lean 声明" value="${esc(ui.query)}"></label>
    </div>
    <div id="matches">${cases || noResults}</div>`;
  }


  function modal(title, html, className = "") {
    dialog.className = className;
    dialog.innerHTML = `<div class="modal-head flex between"><h2 id="panel-heading">${esc(title)}</h2>${tool("close","close","关闭窗口")}</div>
      <div class="modal-content">${html}</div>`;
    if (!dialog.open) dialog.showModal();
    dialog.scrollTop = 0;
    (dialog.querySelector("[autofocus]") || dialog.querySelector("button"))?.focus({preventScroll:true});
  }
  const splitSteps = value => value.split(/\r?\n/).map(s=>s.trim()).filter(Boolean);
  function connectSteps(item) {
    const form=$("#goal-form"), panel=$("#dependencies"), body=$("#parent-options");
    let steps=item?.steps || [], parents=steps.map((_,i)=>new Set(item.parents[i]));
    let dropped=false;
    function count() {
      const edges=parents.reduce((sum,row)=>sum+row.size,0);
      $("#edge-count").textContent=edges ? `${edges} 条前置关系` : "选填";
    }
    function display() {
      if (panel.hidden || !panel.open) return;
      body.innerHTML=map(steps,(s,i)=>`<div class="parent-row">
        <div><b>${pad(i+1)}</b> ${esc(shorten(s,85))}</div>
        ${i ? `<div class="flex wrap"><small>前置</small>${map(steps.slice(0,i),(prior,p)=>
          `<button type="button" data-step="${i}" data-prior="${p+1}" aria-pressed="${parents[i].has(p+1)}"
            aria-label="${pad(i+1)} 依赖 ${pad(p+1)} · ${esc(shorten(prior,85))}" title="${esc(shorten(prior,85))}">${pad(p+1)}</button>`)}</div>` : ""}
        </div>`);
    }
    function sync() {
      const next=splitSteps(form.elements.steps.value);
      // When inserting or deleting rows, keep only unambiguous surviving links.
      // With an unchanged row count, links stay with the numbered positions.
      if (steps.length!==next.length) {
        const updated=next.map(()=>new Set());
        const position=s=>next.indexOf(s)===next.lastIndexOf(s) && steps.indexOf(s)===steps.lastIndexOf(s) ? next.indexOf(s) : -1;
        parents.forEach((row,i)=>row.forEach(n=>{
          const from=position(steps[n-1]), to=position(steps[i]);
          if (from>=0 && from<to) updated[to].add(from+1);
          else dropped=true;
        }));
        parents=updated;
      }
      steps=next;
      panel.hidden=steps.length<2 || steps.length>40;
      $("#edge-warning").hidden=!dropped;
      count(); display();
    }
    form.elements.steps.addEventListener("input",sync);
    panel.addEventListener("toggle",display);
    body.addEventListener("click",e=>{
      const b=e.target.closest("[data-prior]");
      if (!b) return;
      const row=parents[Number(b.dataset.step)], n=Number(b.dataset.prior);
      if (!row.delete(n)) row.add(n);
      b.setAttribute("aria-pressed",String(row.has(n)));
      count();
    });
    sync();
    form.readSteps=()=>{
      sync();
      return {steps, parents:parents.map(row=>Array.from(row))};
    };
  }
  function editForm(id, number) {
    const item = id ? plan.goal(id) : null;
    modal(item ? "编辑定理" : "添加定理", `<form id="goal-form" data-id="${esc(id)}">
      <label>定理名称<input required autofocus maxlength="140" name="title" placeholder="例如：前 n 个奇数之和" value="${esc(item?.title || (number ? "Erdős #"+number : ""))}"></label>
      <label>完整命题<textarea required maxlength="12000" name="statement" rows="4" placeholder="写清对象、假设和结论。例如，对任意自然数 n，前 n 个正奇数之和等于 n²。">${esc(item?.statement)}</textarea></label>
      <label>来源 <small>选填</small><input maxlength="2000" name="source" value="${esc(item?.source || (number ? MMErdos.url(number) : ""))}" placeholder="论文、链接、页码或可复用引理"></label>
      <label>证明子目标 <small>选填，每行一项</small><textarea name="steps" rows="3" placeholder="列出证明这个定理需要补齐的引理">${esc(item?.steps.join("\n"))}</textarea></label>
      <p id="edge-warning" class="warn-text" hidden>已移除无法对应到新行的前置关系，请在保存前核对。</p>
      <details id="dependencies" hidden>
        <summary>设置子目标依赖 <small id="edge-count"></small></summary>
        <p>按证明顺序排列子目标，点选各项依赖的前置编号。未选前置的子目标可以先核对。</p>
        <div id="parent-options"></div>
      </details>
      ${item ? "" : `<fieldset><legend>加入位置</legend><div class="position-options">
        <label><input type="radio" name="where" value="current">设为当前</label>
        <label><input type="radio" name="where" value="next" checked>下一条</label>
        <label><input type="radio" name="where" value="last">计划末尾</label>
      </div></fieldset>`}
      <p id="form-error" role="alert" hidden></p>
      <div class="modal-actions"><span>本地草稿 · 不会启动 Lean</span>${button("close","取消","secondary")}<button class="primary" type="submit">${item?"保存修改":"加入计划"}</button></div>
    </form>`);
    connectSteps(item);
  }
  function detailGoal(g) {
    modal(goalLabel(g),`<h3>${esc(g.title)}</h3><p class="statement">${esc(g.statement)}</p>
      ${formula(g.id)}
      ${g.why ? `<h4>推荐理由</h4><p>${esc(g.why)}</p>` : ""}
      ${g.source ? `<h4>来源</h4>${!g.number ? `<p class="statement">${esc(g.source)}</p>`:""}${sources(g)}` : ""}
      ${g.refs ? `<h4>本地可参考的验收目标</h4>${map(g.refs,([id,name])=>button("ref:"+id+":"+name,icon("seal",14)+esc(name)+icon("go",13),"ref"))}` : ""}
      ${g.steps.length ? `<h4>待证子目标</h4>${stepsList(g)}` : ""}
      <div class="modal-actions">${button("zip:"+g.id,icon("download")+"导出蓝图","secondary")}
        ${draft(g.id) ? button("edit:"+g.id,"编辑","secondary") : ""}
        ${!plan.order.includes(g.id) ? button("prioritize:"+g.id, "加入下一条","primary") :
          plan.focus===g.id && !live() ? button("close","返回","primary") : button("start:"+g.id,"设为当前","primary")}</div>`);
  }
  function claimModal(data,name,showAction) {
    const {claim,block} = lookup(data,name);
    const file = data.sha ? `<p class="fingerprint">整案验收 · ${esc(data.toolchain)}<br>SHA-256 · ${esc(data.sha)}</p>` :
      `<p>${block ? "任务块 · "+esc(statusMap[status(block)][0]) : "直接复用 "+esc(claim.reuse_from)} · 未检查整案回执</p>`;
    modal(data.sha ? "已验收的目标" : "运行中的目标",
      `<h3>${esc(data.title)}</h3>${data.context ? `<p class="theorem-context">${esc(data.context)}</p>` : ""}
      <p class="statement">${esc(claim.statement)}</p>
      <h4>Lean 声明</h4><pre><code>${esc(claim.name)} ${esc(claim.signature)}</code></pre>
      <h4>证明思路</h4><p>${esc(claim.argument || "尚未补齐")}</p>${file}
      ${data.sha ? archiveLinks(data) : ""}
      <div class="modal-actions">${button("close","返回","secondary")}
      ${showAction ? button("archive:"+data.id+":"+name,"在工作台查看"+icon("arrow"),"primary") : ""}</div>`);
  }
  function targetModal(data) {
    const selected=current().claim.name;
    modal("切换定理目标", `<div class="target-list">${map(data.targets,name=>{
      const {claim,block}=lookup(data,name);
      return button("target:"+name,`<span><code>${esc(claim.name)}</code><span>${esc(claim.statement)}</span></span>
        ${selected === name ? icon("aim",18) : block ? badge(status(block)) : badge("verified","复用")}`,"library-target",`aria-pressed="${selected === name}"`);
    })}</div>`);
  }
  function showNode() {
    const b=selectBlock(record());
    modal("证明块 " + pad(b.id) + " · " + b.name,
      map(b.claims,c=>`<section class="node-claim"><code>${esc(c.name)}</code>
       <h4>命题</h4><p>${esc(c.statement)}</p>
       <h4>论证</h4><p>${esc(c.argument || "证明尚待补齐。")}</p>
       ${c.signature !== undefined ? button("target:"+c.name,"定位到这个目标"+icon("go",14),"tiny") : ""}</section>`));
  }
  function download(blob,name) {
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href=url; a.download=name; document.body.append(a); a.click(); a.remove();
    setTimeout(()=>URL.revokeObjectURL(url),30000);
  }

  function route() {
    if (location.hash === "#library") return "results";
    return ["#results", "#plan", "#discover"].includes(location.hash) ? location.hash.slice(1) : "desk";
  }
  function render() {
    const path=route(), active=document.activeElement;
    const action=page.contains(active) ? active?.dataset?.do : "";
    const scroller=$(".task-scroll"), priorMap=$(".auto-scroll");
    const y=scroller?.scrollTop || 0;
    for (const nav of document.querySelectorAll("[data-route]")) {
      if (nav.dataset.route===path) nav.setAttribute("aria-current","page");
      else nav.removeAttribute("aria-current");
    }
    $("#pending-count").textContent=queued().length;
    page.innerHTML = {plan:planPage, results:resultsPage, discover:discoverPage, desk}[path]();
    if (scroller && $(".task-scroll")) $(".task-scroll").scrollTop=y;
    const graph=$(".auto-scroll"), selected=graph?.querySelector('[aria-pressed=true]');
    if (graph?.clientWidth && selected) {
      graph.scrollLeft=priorMap?.scrollLeft || 0;
      graph.scrollTop=priorMap?.scrollTop || 0;
      const x=selected.offsetLeft, y=selected.offsetTop;
      if (x<graph.scrollLeft+22 || x>graph.scrollLeft+graph.clientWidth-22) graph.scrollLeft=x-graph.clientWidth/2;
      if (y<graph.scrollTop+22 || y>graph.scrollTop+graph.clientHeight-22) graph.scrollTop=y-graph.clientHeight/2;
    }
    if (action) [...page.querySelectorAll("[data-do]")].find(el=>el.dataset.do===action)?.focus({preventScroll:true});
    $("#origin").innerHTML = live() ? icon("timeline",15) + " 本地运行 · 只读" :
      icon("seal",15) + ` 归档快照 · ${MMLibrary.length} 个案例 · ${MMLibrary.reduce((sum,a)=>sum+a.targets.length,0)} 个验收目标`;
    $("#evidence").textContent = live() ? "任务通过数与整案验收分开统计" : "自建计划仅保存在当前浏览器";
    const runNote=$("#run-notice");
    runNote.hidden=!attached;
    if (attached) {
      const activeJobs=ui.live?.blocks.filter(b=>b.state==="claimed") || [];
      const msg=ui.offline ? "读取运行失败 · " + (ui.live ? "显示上次读取结果":"当前显示归档与计划") :
        !ui.live ? "读取本地运行中…" : !live() ? "已连接本地运行" :
        activeJobs.length ? "已领取 · "+activeJobs.map(b=>b.name+(b.worker?" / "+b.worker:"")).join("，") :
        ui.live.recommended ? "尚无已领取的任务 · 下一块推荐 "+ui.live.blocks[ui.live.recommended-1].name :
        !ui.live.blocks.length ? "直接复用已有声明 · 整案状态请查看验收回执" :
        ui.live.blocks.every(b=>b.state==="verified") ? "任务块已全部通过 · 整案状态请查看验收回执" : "暂无可领取的任务，请核对缺口";
      runNote.innerHTML=`<span>${esc(msg)}</span> ${ui.live?button("live",live()?"查看离线计划":"查看本地运行","tiny"):""}`;
    }
  }
  function focusDesk() {
    if (dialog.open) dialog.close();
    ui.node=0; ui.mode="graph";
    if (route()!=="desk") location.hash="#desk";
    render();
    window.scrollTo(0,0);
  }
  function select(id, name) {
    ui.runningView=false;
    plan.select(id,name);
    persist();
    focusDesk();
  }
  let backup;
  function act(action) {
    const [cmd,id,option]=action.split(":");
    switch(cmd) {
      case "add": return editForm("");
      case "new-problem": return editForm("",Number(id));
      case "lookup": ui.query="#"+id; location.hash="#results"; break;
      case "prioritize":
        plan.prioritize(id); persist(); dialog.close(); render(); notify("已加入计划，排在下一条"); break;
      case "defer":
        plan.defer(id); persist(); render(); notify("已移回选题库"); break;
      case "edit": return editForm(id);
      case "close": return dialog.close();
      case "detail": return detailGoal(plan.goal(id));
      case "remove":
        return modal("移除自建定理", `<p>从计划移除「${esc(plan.goal(id).title)}」？本地保存的命题和子目标会一并移除。</p>
          <div class="modal-actions">${button("close","取消","secondary")}${button("confirm:"+id,"确认移除","danger")}</div>`);
      case "confirm":
        plan.remove(id); persist(); dialog.close(); render(); notify("已从计划移除"); break;
      case "raise":
      case "lower": {
        const list=queued().map(g=>g.id);
        const other=list[list.indexOf(id)+(cmd==="raise"?-1:1)];
        if (other) {plan.move(id,plan.order.indexOf(other));persist();render();}
        break;
      }
      case "start":
        select(id); notify("已设为当前证明目标"); break;
      case "mode": ui.mode=id; render(); break;
      case "node": ui.node=Number(id); render(); break;
      case "claim": return claimModal(record(),current().claim.name,false);
      case "ref": return claimModal(plan.archive(id), option,true);
      case "node-info": return showNode();
      case "targets": return targetModal(record());
      case "target":
        if (live()) { ui.runGoal=id; focusDesk(); }
        else select(plan.focus,id);
        break;
      case "archive": select(id,option); break;
      case "zip":
        return download(paperArchive(plan.goal(id)),"math-miner-"+id+".zip");
      case "backup":
        return download(new Blob([JSON.stringify(plan.snapshot(),null,2)],{type:"application/json"}),"math-miner-plan.json");
      case "restore": return $("#import").click();
      case "confirm-import":
        plan=backup; backup=null; damaged=false; ui.runningView=false;
        persist(); dialog.close(); render(); notify("已恢复定理计划"); break;
      case "live":
        ui.runningView=!ui.runningView; focusDesk(); break;
    }
  }

  document.addEventListener("click",e=>{
    const control=e.target.closest("[data-do]");
    if (control && !control.disabled) act(control.dataset.do);
  });
  document.addEventListener("input",e=>{
    if (e.target.id==="query") {
      ui.query = e.target.value;
      const {cases, summary} = resultMatches();
      $("#result-count").textContent = summary;
      $("#matches").innerHTML = cases || noResults;
    }
    if (e.target.id==="ep-query") {
      ui.search=e.target.value; $("#picks").innerHTML=discoveryMatches();
    }
  });
  document.addEventListener("change",async e=>{
    if (e.target.dataset.change==="node") {ui.node=Number(e.target.value);render();$(".jump select")?.focus({preventScroll:true});}
    if (e.target.id==="import" && e.target.files.length) {
      try {
        const data=JSON.parse(await e.target.files[0].text());
        backup=new Plan(MMLibrary,data);
        modal("恢复定理计划",`<p>备份含 ${backup.drafts.length} 条自建定理。确认恢复后将替换当前浏览器的计划和排序。</p>
          <div class="modal-actions">${button("close","取消","secondary")}${button("confirm-import","确认恢复","primary")}</div>`);
      } catch { notify("无法读取备份，原计划未更改。请选择有效的定理计划 JSON。"); }
      e.target.value="";
    }
  });
  dialog.addEventListener("close",()=>{ if (!dialog.open) dialog.replaceChildren(); });
  dialog.addEventListener("submit",e=>{
    e.preventDefault();
    const values = Object.fromEntries(new FormData(e.target));
    const id=e.target.dataset.id;
    try {
      const goal=plan.save({...values,...e.target.readSteps()},values.where,id);
      persist();
      dialog.close();
      if (values.where==="current") { ui.runningView=false; focusDesk(); }
      else if (values.where==="last" || (values.where==="next" && ["library","discover"].includes(route()))) {location.hash="#plan";render();}
      else render();
      notify(id ? "修改已保存" : `已加入${values.where==="current" ? "当前目标" : values.where==="next" ? "下一条定理" : "计划末尾"} · ${shorten(goal.title,36)}`);
    } catch (error) {
      $("#form-error").textContent=error.message;
      $("#form-error").hidden=false;
    }
  });
  window.addEventListener("hashchange",()=>{
    if (dialog.open) dialog.close();
    render(); window.scrollTo(0,0);
  });
  window.addEventListener("storage",e=>{
    if (e.key!==key) return;
    try {
      plan=new Plan(MMLibrary,e.newValue ? JSON.parse(e.newValue) : undefined);
      ui.node=0;
      if (dialog.open && !$("#goal-form")) dialog.close();
      render();
      notify("已同步此浏览器中的计划变动");
    } catch { warn("另一页的定理计划不可读，请先备份本页内容。"); }
  });

  let lastSnapshot="";
  async function syncRun() {
    try {
      const response = await fetch("run.json",{ cache:"no-store",signal:AbortSignal.timeout(8000) });
      if (!response.ok) throw new Error();
      const json=await response.text();
      if (json!==lastSnapshot || ui.offline) {
        const data=JSON.parse(json);
        if (!data.targets.includes(ui.runGoal)) ui.runGoal=data.targets.at(-1);
        ui.live=data; ui.offline=false;
        lastSnapshot=json;
        render();
      }
    } catch {
      if (!ui.offline) {ui.offline=true; if(route()==="desk") render();}
    } finally { setTimeout(syncRun,4000); }
  }
  if (["#compare","#graph","#queue","#notes","#board"].includes(location.hash)) {
    location.replace("designs.html"+location.hash);
    return;
  }
  render();
  if (attached) syncRun();
})();
