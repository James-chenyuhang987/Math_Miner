# 证明依赖图

Erdős #745 · 有限排名与整列弱收敛

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["path-apply · reference"]
    N2["measurable-path · reference"]
    N3["law-prob · reference"]
    N4["layer-apply · reference"]
    N5["coord-continuous · reference"]
    N6["separable · reference"]
    N7["subsequence · reference"]
    N8["limit-index · reference"]
    N9["subseq-iff · reference"]
    N10["project-measure · lemma"]
    N11["paired-eligible · lemma"]
    N12["power-cont · lemma"]
    N13["project-cont · lemma"]
    N14["subproject · lemma"]
    N15["sequence-map · lemma"]
    N16["paired-projection · theorem"]:::target
    N17["prefix-limit · lemma"]
    N18["same-sequence-law · theorem"]:::target
    N19["law-ext · theorem"]:::target
    N20["prefix-converse · lemma"]
    N21["weak-iff-prefix · theorem"]:::target
    N22["exists-limit · lemma"]
    N23["existence-iff · theorem"]:::target
    N24["transfer · theorem"]:::target
    N25["power-limit · theorem"]:::target
    N26["transfer-iff · theorem"]:::target
    N27["shared-subsequence · theorem"]:::target
    N28["critical-all · theorem"]:::target
    N0 -.-> N1
    N0 -.-> N2
    N0 -.-> N3
    N0 -.-> N4
    N0 -.-> N5
    N0 -.-> N6
    N0 -.-> N7
    N0 -.-> N8
    N0 -.-> N9
    N0 -.-> N10
    N0 -.-> N11
    N0 -.-> N12
    N0 -.-> N13
    N5 --> N13
    N0 -.-> N14
    N5 --> N14
    N10 --> N14
    N0 -.-> N15
    N5 --> N15
    N10 --> N15
    N0 -.-> N16
    N5 --> N16
    N4 --> N16
    N2 --> N16
    N1 --> N16
    N10 --> N16
    N0 -.-> N17
    N13 --> N17
    N0 -.-> N18
    N14 --> N18
    N15 --> N18
    N0 -.-> N19
    N18 --> N19
    N6 --> N19
    N15 --> N19
    N0 -.-> N20
    N19 --> N20
    N17 --> N20
    N7 --> N20
    N0 -.-> N21
    N20 --> N21
    N17 --> N21
    N0 -.-> N22
    N20 --> N22
    N17 --> N22
    N7 --> N22
    N0 -.-> N23
    N22 --> N23
    N17 --> N23
    N9 --> N23
    N0 -.-> N24
    N22 --> N24
    N11 --> N24
    N16 --> N24
    N17 --> N24
    N18 --> N24
    N0 -.-> N25
    N22 --> N25
    N12 --> N25
    N0 -.-> N26
    N11 --> N26
    N24 --> N26
    N0 -.-> N27
    N8 --> N27
    N7 --> N27
    N24 --> N27
    N0 -.-> N28
    N3 --> N28
    N15 --> N28
    N27 --> N28
    classDef target stroke-width:3px
```

## Lean 任务

- `map` ← 无待完成的上游任务
- `restrict` ← map
- `paired` ← map
- `product` ← map, restrict
- `limits` ← map, restrict, product
- `exist` ← map, restrict, product, limits
- `transfer` ← map, restrict, product, limits, exist, paired
- `statistic` ← map, restrict, product, limits, exist
- `universal` ← map, restrict, product, limits, exist, paired, transfer
