# 证明依赖图

Erdős #733 · 全直线列表的精确扩张与子列极限

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["erdos-733 · reference"]
    N3["subset-all · reference"]
    N4["finite-both · reference"]
    N5["recover · reference"]
    N6["one-le · reference"]
    N7["extend · reference"]
    N8["full-profile · reference"]
    N9["envelope · reference"]
    N10["line-pairs · lemma"]
    N11["pair-line · lemma"]
    N12["bracket · lemma"]
    N13["crossings · lemma"]
    N14["power-samples · lemma"]
    N15["split-core · lemma"]
    N16["core-iff · lemma"]
    N17["pair-total · theorem"]:::target
    N18["core-step · lemma"]
    N19["reconstruct · theorem"]:::target
    N20["nested · theorem"]:::target
    N21["core-inj · theorem"]:::target
    N22["pad · theorem"]:::target
    N23["core-count · theorem"]:::target
    N24["increasing · theorem"]:::target
    N25["strict · theorem"]:::target
    N26["log-mono · lemma"]
    N27["small · theorem"]:::target
    N28["distance-down · lemma"]
    N29["drop-bound · theorem"]:::target
    N30["transfer-limit · theorem"]:::target
    N31["recurrent · lemma"]
    N32["power-limit · theorem"]:::target
    N33["sample-interval · theorem"]:::target
    N34["power-interval · theorem"]:::target
    N35["closed-interval · theorem"]:::target
    N36["limit-interval · theorem"]:::target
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
    N3 --> N15
    N0 -.-> N16
    N1 --> N16
    N5 --> N16
    N0 -.-> N17
    N10 --> N17
    N11 --> N17
    N0 -.-> N18
    N16 --> N18
    N7 --> N18
    N0 -.-> N19
    N17 --> N19
    N15 --> N19
    N0 -.-> N20
    N18 --> N20
    N0 -.-> N21
    N19 --> N21
    N3 --> N21
    N0 -.-> N22
    N20 --> N22
    N17 --> N22
    N15 --> N22
    N0 -.-> N23
    N21 --> N23
    N4 --> N23
    N0 -.-> N24
    N23 --> N24
    N20 --> N24
    N0 -.-> N25
    N23 --> N25
    N8 --> N25
    N20 --> N25
    N3 --> N25
    N0 -.-> N26
    N24 --> N26
    N6 --> N26
    N2 --> N26
    N4 --> N26
    N0 -.-> N27
    N23 --> N27
    N6 --> N27
    N25 --> N27
    N3 --> N27
    N0 -.-> N28
    N26 --> N28
    N6 --> N28
    N0 -.-> N29
    N26 --> N29
    N28 --> N29
    N0 -.-> N30
    N12 --> N30
    N29 --> N30
    N0 -.-> N31
    N26 --> N31
    N12 --> N31
    N29 --> N31
    N0 -.-> N32
    N14 --> N32
    N30 --> N32
    N0 -.-> N33
    N26 --> N33
    N13 --> N33
    N29 --> N33
    N31 --> N33
    N0 -.-> N34
    N14 --> N34
    N33 --> N34
    N0 -.-> N35
    N9 --> N35
    N33 --> N35
    N0 -.-> N36
    N34 --> N36
    classDef target stroke-width:3px
```

## Lean 任务

- `double` ← 无待完成的上游任务
- `closure` ← 无待完成的上游任务
- `bracket` ← 无待完成的上游任务
- `crossing` ← 无待完成的上游任务
- `recover` ← double
- `lossless` ← double, recover
- `monotone` ← double, recover, lossless, closure
- `padding` ← double, recover, lossless, closure, monotone
- `bounds` ← double, recover, lossless, closure, monotone
- `gap` ← double, recover, lossless, closure, monotone, bounds
- `transfer` ← double, recover, lossless, closure, monotone, bounds, gap, bracket
- `recurrent` ← double, recover, lossless, closure, monotone, bounds, gap, bracket
- `cluster` ← double, recover, lossless, closure, monotone, bounds, gap, bracket, recurrent, crossing
- `powers` ← double, recover, lossless, closure, monotone, bounds, gap, bracket, transfer, recurrent, crossing, cluster
- `limits` ← double, recover, lossless, closure, monotone, bounds, gap, bracket, recurrent, crossing, cluster, powers
