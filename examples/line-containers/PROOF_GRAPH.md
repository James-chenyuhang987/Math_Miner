# 证明依赖图

有限点线系统的容器收缩与计数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["nonnegative · reference"]
    N2["monotonicity · reference"]
    N3["usable · reference"]
    N4["ratio · theorem"]:::target
    N5["supersets · lemma"]
    N6["scale · lemma"]
    N7["thin-free · lemma"]
    N8["local-cover · lemma"]
    N9["tuning · lemma"]
    N10["charge-once · theorem"]:::target
    N11["fraction · lemma"]
    N12["cost-edge · lemma"]
    N13["cost-line · theorem"]:::target
    N14["total-charge · lemma"]
    N15["halve · lemma"]
    N16["one-step · theorem"]:::target
    N17["cascade · theorem"]:::target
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
    N2 --> N10
    N0 -.-> N11
    N4 --> N11
    N5 --> N11
    N0 -.-> N12
    N11 --> N12
    N6 --> N12
    N0 -.-> N13
    N12 --> N13
    N0 -.-> N14
    N10 --> N14
    N13 --> N14
    N8 --> N14
    N1 --> N14
    N0 -.-> N15
    N14 --> N15
    N0 -.-> N16
    N15 --> N16
    N7 --> N16
    N9 --> N16
    N3 --> N16
    N0 -.-> N17
    N16 --> N17
    classDef target stroke-width:3px
```

## Lean 任务

- `ratio` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `model-edge` ← 无待完成的上游任务
- `linear` ← 无待完成的上游任务
- `choose` ← 无待完成的上游任务
- `supersets` ← ratio
- `cost` ← ratio, supersets, scale
- `charge` ← ratio, supersets, scale, cost, model-edge, linear
- `shrink` ← ratio, supersets, scale, cost, model-edge, linear, charge
- `one-step` ← ratio, supersets, scale, cost, model-edge, linear, charge, shrink, choose
- `repeat` ← ratio, supersets, scale, cost, model-edge, linear, charge, shrink, choose, one-step
