// Reviewed reading list. These are targets for local formalization, never receipts.
const MMErdos = (() => {
  const url = n => "https://www.erdosproblems.com/" + n;
  const checked = "2026-12-15";
  const cards = [
    {
      number:607, topic:"离散几何", match:"直接复用 #733",
      title:"直线点数集合的计数上界",
      statement:"设 P 是实平面上由 n 个不同点组成的集合。对每条至少经过其中两点的直线 ℓ，记下点数 |ℓ ∩ P|，相同的数只保留一次，得到集合 A(P)。记 G(n) 为遍历所有这样的 P 得到的不同集合 A(P) 的数量。\n证明存在常数 C > 0，使所有充分大的 n 都满足 G(n) ≤ exp(C√n)。",
      summary:"平面上 n 个点确定的每条直线各含几个点？把这些点数去重，证明所得集合的可能总数 G(n) 至多为 exp(C√n)。",
      why:"已验收的 #733 保留重数。例如三个不共线点给出 [2, 2, 2]，去重后得到 {2}。集合种数不超过列表种数。",
      reading:["Szemerédi–Trotter · 定理 4","https://trotter.math.gatech.edu/papers/38.pdf#page=10"],
      refs:[["erdos-733-lower","Lower733.finite_both"],["erdos-733","Miner733.erdos_733"]],
      parents:[[],[1],[]],
      steps:[
        "证明对任意有限平面点集，把全部确定直线的点数排序，再去重所得的有限集恰好等于 A(P)。",
        "证明每个可实现的 A(P) 都在全直线列表的去重映射的像中，并用有限像的基数界控制 G(n)。",
        "独立证明全直线列表数至多为 exp(C√n)。用 Lower733.finite_both 比较全直线列表与可选直线列表，再代入 Miner733.erdos_733 的上界。"
      ]
    },
    {
      number:716, topic:"极值组合", match:"三角形移除引理",
      title:"三元超图的 (6,3) 定理",
      statement:"设 H 是 n 个顶点的简单三元超图，任意三条不同超边的并至少含七个顶点。证明对此类超图，最大边数是 o(n²)。即对任意 ε > 0，存在 N，使所有 n ≥ N 时每个这样的 H 都有 |E(H)| ≤ εn²。",
      summary:"任意三条不同的三元边合起来至少覆盖七个顶点。证明满足此条件的超图最多有 o(n²) 条边。",
      why:"可先把超边编码成边不相交的三角形，再核对 Mathlib 中的三角形移除引理。关键是排除编码后额外出现的三角形。",
      reading:["Mathlib · 三角形移除引理","https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Triangle/Removal.html"],
      parents:[[],[1],[2]],
      steps:[
        "证明共用两个顶点的两条超边构成孤立的四点分量，删除这类分量只损失 O(n) 条边。",
        "把余下的每条三元边变成一个三角形，证明每条图边恰好属于一个三角形。",
        "用三角形移除引理比较必须删除的边数与三角形总数，推出超边数是 o(n²)。"
      ]
    },
    {
      number:748, topic:"加法组合", match:"容器计数",
      title:"无和子集的数量级",
      statement:"令 f(n) 为集合 {1,…,n} 中不含 x + y = z 解的子集数，其中 x、y、z 都属于该子集，允许 x = y。证明当 n 趋于无穷时，log₂ f(n) / n → 1/2。",
      summary:"若集合中任意两数之和都不在集合中，称它为无和集。证明 {1,…,n} 的无和子集总数为 2^(n/2+o(n))。",
      why:"先用上半区间给出下界，再对照 Green 的计数证明。已有容器模块能帮助控制容器数，容器大小还需要独立估计。",
      reading:["Ben Green · The Cameron–Erdős Conjecture","https://arxiv.org/abs/math/0304058"],
      refs:[["hypergraph-containers","HC.containers"]],
      parents:[[],[],[2]],
      steps:[
        "证明 {⌊n/2⌋+1,…,n} 的每个子集都是无和集。",
        "对照 Green 的证明，建立由 2^o(n) 个集合覆盖全部无和集的引理，并控制每个集合中可取的子集数。",
        "对覆盖中的每个集合分别计数，再求和得到总数的上界 2^(n/2+o(n))。"
      ]
    },
    {
      number:728, topic:"数论", match:"已有证明讲解",
      title:"阶乘整除的对数间距",
      statement:"给定任意两个实数 0 < C₁ < C₂，证明存在无穷多组自然数 (a,b,n)，满足 a! b! 整除 n! (a+b−n)!，且 C₁ log n < a+b−n < C₂ log n。这里 log 是自然对数。",
      summary:"构造无穷多组满足阶乘整除关系的整数，使差值 a+b−n 落在指定的对数区间内。",
      why:"已有把 Lean 证明转回数学论证的逐步讲解，可以反向检查 Math Miner 拆分出来的整除、赋值和参数选择步骤。",
      reading:["Nat Sothanaphan · 证明讲解","https://arxiv.org/abs/2601.07421"],
      parents:[[],[1],[2]],
      steps:[
        "取 n = 2m、a = m+k、b = m，把阶乘整除化为二项式系数 C(m+k,k) 整除 C(2m,m)。",
        "按素数逐一比较两个二项式系数的赋值，分别处理小素数和大素数。",
        "按给定常数选择无穷多组 (m,k)，同时满足赋值约束与 C₁ log(2m) < k < C₂ log(2m)。"
      ]
    }
  ].map(item => ({
    ...item, id:"erdos-"+item.number, title:"Erdős #"+item.number+" · "+item.title,
    source:"T. F. Bloom, Erdős Problem #"+item.number+" · "+url(item.number)+"\n"+item.reading.join(" · ")
  }));
  function problemNumber(value) {
    const match = value.trim().match(/^(?:https?:\/\/(?:www\.)?erdosproblems\.com\/(?:latex\/)?|(?:erd[oő]s\s*)?#?)?([1-9]\d{0,5})\/?(?:[?#].*)?$/i);
    return match ? Number(match[1]) : null;
  }
  return {cards, url, checked, problemNumber};
})();
if (typeof module !== "undefined") module.exports = MMErdos;
