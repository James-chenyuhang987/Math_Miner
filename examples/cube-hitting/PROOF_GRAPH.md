# 证明依赖图

有限布尔立方的击中集上界

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["fibres · lemma"]
    N2["sum-miss · lemma"]
    N3["pair-value · lemma"]
    N4["miss-bounds · lemma"]
    N5["weight-far · lemma"]
    N6["weight-split · lemma"]
    N7["mean-equal · theorem"]:::target
    N8["mean-le · theorem"]:::target
    N9["weight-bounds · lemma"]
    N10["weight-mono · lemma"]
    N11["pair-mean · theorem"]:::target
    N12["union-loss · lemma"]
    N13["neighbor-sum · lemma"]
    N14["increment · theorem"]:::target
    N15["total · lemma"]
    N16["count · theorem"]:::target
    N17["exp-count · theorem"]:::target
    N18["degree-bound · theorem"]:::target
    N0 -.-> N1
    N0 -.-> N2
    N0 -.-> N3
    N0 -.-> N4
    N0 -.-> N5
    N0 -.-> N6
    N0 -.-> N7
    N1 --> N7
    N2 --> N7
    N0 -.-> N8
    N1 --> N8
    N2 --> N8
    N0 -.-> N9
    N4 --> N9
    N0 -.-> N10
    N4 --> N10
    N0 -.-> N11
    N8 --> N11
    N3 --> N11
    N0 -.-> N12
    N4 --> N12
    N9 --> N12
    N0 -.-> N13
    N11 --> N13
    N0 -.-> N14
    N7 --> N14
    N13 --> N14
    N12 --> N14
    N9 --> N14
    N5 --> N14
    N10 --> N14
    N6 --> N14
    N0 -.-> N15
    N14 --> N15
    N0 -.-> N16
    N15 --> N16
    N9 --> N16
    N0 -.-> N17
    N16 --> N17
    N0 -.-> N18
    N17 --> N18
    classDef target stroke-width:3px
```

## Lean 任务

- `split` ← 无待完成的上游任务
- `bounds` ← 无待完成的上游任务
- `split-weight` ← 无待完成的上游任务
- `mean` ← split
- `loss` ← bounds
- `pair` ← split, mean
- `overlap` ← split, mean, pair
- `step` ← split, mean, pair, bounds, split-weight, loss, overlap
- `decay` ← split, mean, pair, bounds, split-weight, loss, overlap, step
- `hits` ← split, mean, pair, bounds, split-weight, loss, overlap, step, decay
- `exp` ← split, mean, pair, bounds, split-weight, loss, overlap, step, decay, hits
- `degree` ← split, mean, pair, bounds, split-weight, loss, overlap, step, decay, hits, exp
