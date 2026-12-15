# 证明依赖图

Erdős #733 · 共点直线列表的精确计数与分拆常数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["fresh-line · reference"]
    N3["avoid · reference"]
    N4["count-insert · reference"]
    N5["recover · reference"]
    N6["finite-both · reference"]
    N7["one-le · reference"]
    N8["core-inj · reference"]
    N9["bound · reference"]
    N10["limit-interval · reference"]
    N11["part-log-limit · reference"]
    N12["part-one-le · reference"]
    N13["subset-full · lemma"]
    N14["cost-bound · theorem"]:::target
    N15["encode-decompose · lemma"]
    N16["decode · lemma"]
    N17["improvement · theorem"]:::target
    N18["fresh-ray · lemma"]
    N19["add-ray · lemma"]
    N20["core-bound · lemma"]
    N21["encode-inj · theorem"]:::target
    N22["new-spoke · lemma"]
    N23["build · theorem"]:::target
    N24["encoded-realization · theorem"]:::target
    N25["characterize · theorem"]:::target
    N26["image-core · theorem"]:::target
    N27["pencil-count · theorem"]:::target
    N28["full-lower · theorem"]:::target
    N29["pencil-limit · theorem"]:::target
    N30["log-ratio-eq · lemma"]
    N31["pencil-rate-le · lemma"]
    N32["ratio-criterion · theorem"]:::target
    N33["liminf-bound · theorem"]:::target
    N34["lower-exp · theorem"]:::target
    N35["equality-criterion · theorem"]:::target
    N36["all-subsequences · theorem"]:::target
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
    N0 -.-> N14
    N0 -.-> N15
    N0 -.-> N16
    N0 -.-> N17
    N0 -.-> N18
    N3 --> N18
    N2 --> N18
    N0 -.-> N19
    N3 --> N19
    N4 --> N19
    N0 -.-> N20
    N14 --> N20
    N0 -.-> N21
    N15 --> N21
    N0 -.-> N22
    N19 --> N22
    N18 --> N22
    N0 -.-> N23
    N22 --> N23
    N0 -.-> N24
    N1 --> N24
    N23 --> N24
    N5 --> N24
    N0 -.-> N25
    N20 --> N25
    N8 --> N25
    N16 --> N25
    N24 --> N25
    N13 --> N25
    N0 -.-> N26
    N20 --> N26
    N16 --> N26
    N24 --> N26
    N0 -.-> N27
    N8 --> N27
    N21 --> N27
    N6 --> N27
    N26 --> N27
    N13 --> N27
    N0 -.-> N28
    N6 --> N28
    N27 --> N28
    N13 --> N28
    N0 -.-> N29
    N11 --> N29
    N27 --> N29
    N0 -.-> N30
    N7 --> N30
    N12 --> N30
    N27 --> N30
    N0 -.-> N31
    N28 --> N31
    N12 --> N31
    N27 --> N31
    N0 -.-> N32
    N30 --> N32
    N29 --> N32
    N0 -.-> N33
    N9 --> N33
    N29 --> N33
    N31 --> N33
    N0 -.-> N34
    N7 --> N34
    N29 --> N34
    N31 --> N34
    N0 -.-> N35
    N32 --> N35
    N0 -.-> N36
    N33 --> N36
    N10 --> N36
    classDef target stroke-width:3px
```

## Lean 任务

- `ray` ← 无待完成的上游任务
- `budget` ← 无待完成的上游任务
- `encode` ← 无待完成的上游任务
- `decode` ← 无待完成的上游任务
- `spoke` ← ray
- `realize` ← ray, spoke
- `classify` ← ray, spoke, budget, decode, realize
- `count` ← ray, spoke, budget, encode, decode, realize, classify
- `asymptotic` ← ray, spoke, budget, encode, decode, realize, classify, count
- `lower` ← ray, spoke, budget, encode, decode, realize, classify, count, asymptotic
- `criterion` ← ray, spoke, budget, encode, decode, realize, classify, count, asymptotic
- `improve` ← ray, spoke, budget, encode, decode, realize, classify, count, asymptotic, lower
