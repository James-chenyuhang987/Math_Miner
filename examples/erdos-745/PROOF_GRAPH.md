# 证明依赖图

Erdős #745 · 第二大连通分量的临界阶与非临界对数常数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["mean · reference"]
    N2["moment · reference"]
    N3["path · reference"]
    N4["balance · reference"]
    N5["reverse · lemma"]
    N6["tree-log · reference"]
    N7["sub · reference"]
    N8["super · reference"]
    N9["middle · reference"]
    N10["whp · lemma"]
    N11["mean-tail · lemma"]
    N12["finite-high · lemma"]
    N13["log-low · lemma"]
    N14["log-high · lemma"]
    N15["finite-low · lemma"]
    N16["large · theorem"]:::target
    N17["kss · theorem"]:::target
    N18["away · theorem"]:::target
    N19["small · theorem"]:::target
    N20["both · lemma"]
    N21["below · theorem"]:::target
    N22["log · theorem"]:::target
    N23["effective · theorem"]:::target
    N24["critical · theorem"]:::target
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
    N1 --> N11
    N2 --> N11
    N0 -.-> N12
    N3 --> N12
    N4 --> N12
    N0 -.-> N13
    N6 --> N13
    N0 -.-> N14
    N7 --> N14
    N8 --> N14
    N9 --> N14
    N0 -.-> N15
    N11 --> N15
    N0 -.-> N16
    N12 --> N16
    N0 -.-> N17
    N14 --> N17
    N0 -.-> N18
    N10 --> N18
    N13 --> N18
    N14 --> N18
    N0 -.-> N19
    N15 --> N19
    N0 -.-> N20
    N5 --> N20
    N15 --> N20
    N12 --> N20
    N0 -.-> N21
    N18 --> N21
    N0 -.-> N22
    N19 --> N22
    N0 -.-> N23
    N20 --> N23
    N0 -.-> N24
    N23 --> N24
    classDef target stroke-width:3px
```

## Lean 任务

- `second-moment` ← 无待完成的上游任务
- `upper` ← 无待完成的上游任务
- `away-low` ← 无待完成的上游任务
- `away-high` ← 无待完成的上游任务
- `intersection` ← 无待完成的上游任务
- `lower` ← second-moment
- `large` ← upper
- `supercritical` ← away-high
- `asymptotic` ← away-low, away-high, intersection
- `small` ← second-moment, lower
- `joint` ← second-moment, lower, upper
- `below` ← away-low, away-high, intersection, asymptotic
- `log` ← second-moment, lower, small
- `cutoff` ← second-moment, lower, upper, joint
- `critical` ← second-moment, lower, upper, joint, cutoff
