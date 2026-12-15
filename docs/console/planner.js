// The roadmap is deliberately separate from verification receipts and replay slots.
const MMRoadmap = (() => {
  "use strict";
  const suggestions = [
    MMErdos.cards[0],
    {
      id: "suggested-733",
      related:733,
      title: "Erdős #733 · 稠密列表的平方抽样判据",
      statement: "给定 n 个不同的平面点，把每条至少经过两点的直线所含的点数按非降序排列。记不同列表的数量为 f(n)。落在至少三条各含三个或更多点的直线上的点称为例外点。记 B(n,e) 为每种实现都需要超过 e 个例外点的列表数。\n对任意实数 L，证明 log f(n) / √n → L 当且仅当 log B(k²,k) / k → L。",
      summary: "把全部直线列表的增长率收敛问题，化为只研究 k² 个点且每种实现都含超过 k 个例外点的列表。",
      why: "平方抽样和删去低例外点列表的两个引理均已通过验收。先合并它们，收敛性本身仍待证明。",
      source: "Erdős #733 · Profile733.power_limit、Dense733.same_rate",
      refs: [["erdos-733-profile", "Profile733.power_limit"], ["erdos-733-dense", "Dense733.same_rate"]],
      parents: [[],[],[1]],
      steps: [
        "对齐两个案例中全直线列表的计数定义，并取 e(n) = ⌊√n⌋，证明 e(n)/n → 0。",
        "对任意实数 L，将全序列收敛到 L 等价地改写成在 n = k² 的子列上收敛到 L。",
        "在 n = k² 上用 Dense733.same_rate 证明 log f(k²)/k 与 log B(k²,k)/k 之差趋于 0。"
      ],
    },
    {
      id: "suggested-745",
      related:745,
      title: "Erdős #745 · 有理临界参数下的前缀收敛",
      statement: "任取有理数 t 和正整数 r。在 n 个顶点的独立边随机图中，边概率取 1/n + t·n^(−4/3)，只考虑概率合法的充分大的 n。将连通分量大小按非增序排列，缺项补零。证明前 r 项各除以 n^(2/3) 后构成的随机向量，在 n → ∞ 时联合依分布收敛。",
      summary: "证明在每个有理临界参数下，前 r 个连通分量大小经归一化后的联合分布沿全序列收敛。",
      why: "已有全序列判据可把这个结论推广到实参数和两种随机图模型。现有的子列收敛尚不足以完成这一步。",
      source: "Erdős #745 · Curve745.full_criterion",
      refs: [["erdos-745-curve", "Curve745.full_criterion"]],
      parents: [[],[1],[1]],
      steps: [
        "把有理临界参数和固定前缀长度写入独立边模型的目标陈述。",
        "利用已验收的紧性结果提取有限前缀的收敛子列。",
        "证明任意两条收敛子列的联合极限相同。"
      ],
    }
  ];
  const key = "math-miner:roadmap:v1";
  const clean = (s, max) => {
    if (typeof s !== "string" || s.length > max) throw new Error("定理字段格式或长度无效。");
    return s.replace(/\r\n?/g, "\n").trim();
  };
  function fields(item) {
    const title = clean(item.title, 140);
    const statement = clean(item.statement, 12000);
    const source = clean(item.source ?? "", 2000);
    if (!title || !statement) throw new Error("请填写定理名称和完整命题。");
    if (!Array.isArray(item.steps) || item.steps.length > 40) throw new Error("最多填写 40 个子目标。");
    const steps = item.steps.map(v => clean(v, 2000)).filter(Boolean);
    const raw = item.parents === undefined ? steps.map(()=>[]) : item.parents;
    if (!Array.isArray(raw) || raw.length !== steps.length) throw new Error("子目标与前置关系的数量不符。");
    // Step numbers are one-based and always point backwards in the entered order.
    const parents = raw.map((row,i)=>{
      if (!Array.isArray(row) || row.length > i || new Set(row).size !== row.length ||
          row.some(n=>!Number.isInteger(n) || n < 1 || n > i)) throw new Error("前置关系无效，请检查子目标的顺序。");
      return row.slice().sort((a,b)=>a-b);
    });
    return {title, statement, source, steps, parents};
  }
  const identity = goal => goal.title.normalize().replace(/\s+/g,"").toLowerCase();
  class Plan {
    constructor(library, state) {
      this.library = library;
      this.drafts = [];
      this.order = suggestions.map(t => t.id);
      this.focus = "erdos-732-sharp";
      this.target = "Sharp732.exact_constant";
      if (state !== undefined) this.load(state);
    }
    goal(id) {
      return this.drafts.find(t => t.id === id) || suggestions.find(t => t.id === id) ||
        MMErdos.cards.find(t => t.id === id);
    }
    archive(id) { return this.library.find(t => t.id === id); }
    pending() { return this.order.filter(id => id !== this.focus).map(id => this.goal(id)); }
    prioritize(id) {
      if (!MMErdos.cards.some(t => t.id === id)) throw new Error("找不到这道题。");
      if (!this.order.includes(id)) this.order.push(id);
      this.move(id,0);
    }
    defer(id) {
      if (!this.goal(id)?.number || !this.order.includes(id)) return;
      this.order.splice(this.order.indexOf(id),1);
      if (this.focus === id) this.select(this.order[0]);
    }
    select(id, name = "") {
      const record = this.archive(id);
      if (!record && !this.order.includes(id)) throw new Error("找不到此定理。");
      if (name && !record?.targets.includes(name)) throw new Error("目标与归档不匹配。");
      if (id !== this.focus && this.goal(this.focus)) this.move(this.focus, this.order.length - 1);
      this.focus = id;
      this.target = record ? name || record.targets.at(-1) : "";
    }
    move(id, index) {
      const old = this.order.indexOf(id);
      if (old < 0 || index < 0 || index >= this.order.length) return;
      this.order.splice(old, 1);
      this.order.splice(index, 0, id);
    }
    save(data, where, id) {
      const entry = fields(data);
      if ([...this.drafts,...suggestions,...MMErdos.cards].some(t => t.id !== id && identity(t) === identity(entry))) {
        throw new Error("计划中已有同名定理，请修改名称或编辑原条目。");
      }
      if (id) {
        const draft = this.drafts.find(d => d.id === id);
        if (!draft) throw new Error("只有自己加入的定理可以编辑。");
        Object.assign(draft, entry);
        return draft;
      }
      const uid = Array.from(crypto.getRandomValues(new Uint8Array(12)), b => b.toString(16).padStart(2,"0")).join("");
      const draft = { id: "goal-" + uid, ...entry };
      this.drafts.push(draft);
      if (where === "last") this.order.push(draft.id);
      else this.order.unshift(draft.id);
      if (where === "current") this.select(draft.id);
      return draft;
    }
    remove(id) {
      const pos = this.drafts.findIndex(d => d.id === id);
      if (pos < 0) throw new Error("只能移除自己加入的定理。");
      this.drafts.splice(pos, 1);
      this.order.splice(this.order.indexOf(id), 1);
      if (this.focus === id) this.select(this.order[0]);
    }
    snapshot() {
      return {version: 1, focus: this.focus, target: this.target, order: this.order.slice(),
        drafts: this.drafts.map(t => ({...t, steps:t.steps.slice(), parents:t.parents.map(p=>p.slice())}))};
    }
    load(state) {
      if (state?.version !== 1 || !Array.isArray(state.drafts) || !Array.isArray(state.order)) {
        throw new Error("请选择 Math Miner 的定理计划备份。");
      }
      const drafts = state.drafts.map(t => {
        if (typeof t.id !== "string" || !/^goal-[0-9a-f]{24}$/.test(t.id)) throw new Error("定理编号无效。");
        return {id:t.id, ...fields(t)};
      });
      const all = [...suggestions.filter(g=>!g.number), ...drafts, ...MMErdos.cards.filter(t=>state.order.includes(t.id))];
      const ids = new Set(all.map(t => t.id));
      if (state.order.length !== all.length || ids.size !== all.length ||
          new Set(all.map(identity)).size !== all.length || state.order.some(id => !ids.delete(id))) {
        throw new Error("备份中存在重复或缺失的定理。");
      }
      this.drafts = drafts;
      this.order = state.order.slice();
      this.select(state.focus, state.target);
    }
  }

  function conclusions(parents) {
    const used = new Set(parents.flat());
    return parents.map((_,i)=>i+1).filter(n=>!used.has(n));
  }
  // Only paper nodes and explicit gaps. A plan import can never certify a proof.
  function blueprint(goal) {
    const { title, statement, steps, source, parents } = fields(goal);
    const lines = [];
    function addNode(id, kind, claim) {
      const start = lines.length + 1;
      lines.push(...claim.split(/\r\n|[\n\r\v\f\u001c-\u001e\u0085\u2028\u2029]/));
      return {id, kind, statement:claim, argument:"", source:{id:"notes", lines:[start,lines.length]},
        gaps:["对照原始资料核对命题，补全证明并审查依赖。"]};
    }
    const stepId = n => "step-" + n;
    const nodes = steps.map((s,i) => ({...addNode(stepId(i+1), "lemma", s),
      proof_dependencies:parents[i].map(stepId)}));
    const target = addNode("target", "theorem", statement);
    target.proof_dependencies = conclusions(parents).map(stepId);
    const citation = {id:"notes", path:"source.txt"};
    if (source) {
      citation.locator = source;
      lines.push("", source);
    }
    return { "case.json": JSON.stringify({version:1, title, sources:[citation], targets:["target"],
      nodes:[...nodes, target]}, null, 2) + "\n", "source.txt": lines.join("\n") + "\n" };
  }
  return {Plan, suggestions, key, blueprint, conclusions};
})();
if (typeof module !== "undefined") module.exports = MMRoadmap;
