# 证明依赖图

Erdős #733 · 全直线计数的构造下界与双边估计

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["erdos-733 · reference"]
    N3["row-line · lemma"]
    N4["meet-finite · lemma"]
    N5["count-insert · lemma"]
    N6["subset-all · lemma"]
    N7["recover · lemma"]
    N8["split-parts · lemma"]
    N9["radius · lemma"]
    N10["log-error · lemma"]
    N11["fresh-line · lemma"]
    N12["avoid · lemma"]
    N13["finite-both · theorem"]:::target
    N14["grow · lemma"]
    N15["extend · lemma"]
    N16["empty-profile · lemma"]
    N17["realize · lemma"]
    N18["full-profile · theorem"]:::target
    N19["count-codes · lemma"]
    N20["one-le · theorem"]:::target
    N21["two-codes · lemma"]
    N22["partition-bound · theorem"]:::target
    N23["rectangle · theorem"]:::target
    N24["square · theorem"]:::target
    N25["four-pow · lemma"]
    N26["log-bound · theorem"]:::target
    N27["rate-lower · lemma"]
    N28["exp-lower · theorem"]:::target
    N29["envelope · theorem"]:::target
    N30["two-sided · theorem"]:::target
    N31["original-estimate · theorem"]:::target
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
    N3 --> N11
    N0 -.-> N12
    N1 --> N12
    N4 --> N12
    N0 -.-> N13
    N2 --> N13
    N6 --> N13
    N0 -.-> N14
    N12 --> N14
    N5 --> N14
    N0 -.-> N15
    N11 --> N15
    N14 --> N15
    N0 -.-> N16
    N15 --> N16
    N0 -.-> N17
    N16 --> N17
    N15 --> N17
    N0 -.-> N18
    N1 --> N18
    N17 --> N18
    N7 --> N18
    N0 -.-> N19
    N13 --> N19
    N18 --> N19
    N0 -.-> N20
    N13 --> N20
    N18 --> N20
    N0 -.-> N21
    N19 --> N21
    N0 -.-> N22
    N19 --> N22
    N8 --> N22
    N0 -.-> N23
    N21 --> N23
    N0 -.-> N24
    N23 --> N24
    N0 -.-> N25
    N24 --> N25
    N0 -.-> N26
    N25 --> N26
    N20 --> N26
    N9 --> N26
    N0 -.-> N27
    N26 --> N27
    N10 --> N27
    N0 -.-> N28
    N20 --> N28
    N27 --> N28
    N0 -.-> N29
    N2 --> N29
    N13 --> N29
    N20 --> N29
    N27 --> N29
    N0 -.-> N30
    N2 --> N30
    N28 --> N30
    N13 --> N30
    N0 -.-> N31
    N30 --> N31
    classDef target stroke-width:3px
```

## Lean 任务

- `rows` ← 无待完成的上游任务
- `avoid` ← 无待完成的上游任务
- `finite` ← 无待完成的上游任务
- `radius` ← 无待完成的上游任务
- `error` ← 无待完成的上游任务
- `grow` ← avoid
- `blocks` ← rows, avoid, grow
- `recover` ← rows, avoid, grow, blocks
- `encode` ← rows, avoid, grow, blocks, finite, recover
- `positive` ← rows, avoid, grow, blocks, finite, recover
- `rectangle` ← rows, avoid, grow, blocks, finite, recover, encode
- `partition` ← rows, avoid, grow, blocks, finite, recover, encode
- `square` ← rows, avoid, grow, blocks, finite, recover, encode, rectangle
- `log` ← rows, avoid, grow, blocks, finite, recover, encode, rectangle, square, positive, radius
- `lower` ← rows, avoid, grow, blocks, finite, recover, encode, rectangle, square, positive, radius, log, error
- `merge` ← rows, avoid, grow, blocks, finite, recover, encode, rectangle, square, positive, radius, log, error, lower
- `envelope` ← rows, avoid, grow, blocks, finite, recover, encode, rectangle, square, positive, radius, log, error, lower
