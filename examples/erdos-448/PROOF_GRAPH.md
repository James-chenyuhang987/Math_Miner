# 证明依赖图

Erdős #448 · 因子分布与零密度例外集

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["occupancy · definition"]
    N1["cutoffs · reference"]
    N2["markov · lemma"]
    N3["events · definition"]
    N4["bins · lemma"]
    N5["mass · lemma"]
    N6["energy · lemma"]
    N7["pair-scale · reference"]
    N8["prime-means · reference"]
    N9["moment · reference"]
    N10["small-support · reference"]
    N11["rankin · reference"]
    N12["powerful · lemma"]
    N13["density-order · lemma"]
    N14["cover · lemma"]
    N15["reduction · lemma"]
    N16["scales · lemma"]
    N17["exceptional · lemma"]
    N18["weighted · lemma"]
    N19["transfer · lemma"]
    N20["pointwise · lemma"]
    N21["means · lemma"]
    N22["squarefree · lemma"]
    N23["finite · lemma"]
    N24["prefix · lemma"]
    N25["ht-upper · theorem"]:::target
    N26["power · lemma"]
    N27["interval-bridge · lemma"]
    N28["et-upper · theorem"]:::target
    N29["uniform-gap · theorem"]:::target
    N30["negative · theorem"]:::target
    N31["c4-negative · theorem"]:::target
    N32["interval-negative · theorem"]:::target
    N0 -.-> N3
    N0 -.-> N4
    N0 -.-> N5
    N0 -.-> N6
    N0 -.-> N7
    N0 -.-> N8
    N0 -.-> N9
    N0 -.-> N10
    N0 -.-> N11
    N3 -.-> N12
    N3 -.-> N13
    N3 -.-> N14
    N0 -.-> N15
    N6 --> N15
    N0 -.-> N16
    N7 --> N16
    N0 -.-> N17
    N9 --> N17
    N0 -.-> N18
    N10 --> N18
    N3 -.-> N19
    N12 --> N19
    N5 --> N19
    N3 -.-> N20
    N15 --> N20
    N16 --> N20
    N0 -.-> N21
    N8 --> N21
    N18 --> N21
    N11 --> N21
    N3 -.-> N22
    N1 --> N22
    N17 --> N22
    N21 --> N22
    N2 --> N22
    N20 --> N22
    N22 --> N23
    N19 --> N23
    N3 -.-> N24
    N23 --> N24
    N3 -.-> N25
    N24 --> N25
    N13 --> N25
    N3 -.-> N26
    N24 --> N26
    N13 --> N26
    N3 -.-> N27
    N4 --> N27
    N24 --> N27
    N3 -.-> N28
    N26 --> N28
    N3 -.-> N29
    N26 --> N29
    N3 -.-> N30
    N29 --> N30
    N3 -.-> N31
    N29 --> N31
    N14 --> N31
    N3 -.-> N32
    N27 --> N32
    N30 --> N32
    classDef target stroke-width:3px
```

## Lean 任务

- `bins` ← 无待完成的上游任务
- `powerful` ← 无待完成的上游任务
- `mass` ← 无待完成的上游任务
- `energy` ← 无待完成的上游任务
- `weighted` ← 无待完成的上游任务
- `markov` ← 无待完成的上游任务
- `transfer` ← powerful, mass
- `reduction` ← energy
- `means` ← weighted
- `scales` ← energy, reduction
- `squarefree` ← energy, reduction, scales, weighted, means, markov
- `prefix` ← powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer
- `density` ← powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer, prefix
- `power` ← powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer, prefix, density
- `negative` ← powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer, prefix, density, power
- `interval` ← bins, powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer, prefix, density, power, negative
- `c4` ← powerful, mass, energy, reduction, scales, weighted, means, markov, squarefree, transfer, prefix, density, power, negative
