# 证明依赖图

Erdős #732：块相容序列的双边计数估计

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["design · definition"]
    N1["plane · definition"]
    N2["head · definition"]
    N3["bertrand · reference"]
    N4["binomial-estimate · lemma"]
    N5["union-estimate · lemma"]
    N6["exponent-bound · lemma"]
    N7["finite-profiles · lemma"]
    N8["profile-length · lemma"]
    N9["pair-overlap · lemma"]
    N10["plane-existence · reference"]
    N11["completion · lemma"]
    N12["prefix-count · lemma"]
    N13["injection · lemma"]
    N14["asymptotic-bridge · lemma"]
    N15["monotonicity · lemma"]
    N16["large-index · lemma"]
    N17["exact-bound · theorem"]:::target
    N18["large-prefix · lemma"]
    N19["erdos-732 · theorem"]:::target
    N20["encoding-bound · lemma"]
    N21["upper-bound · theorem"]:::target
    N22["two-sided · theorem"]:::target
    N0 -.-> N7
    N0 -.-> N8
    N0 -.-> N9
    N1 -.-> N10
    N1 -.-> N11
    N0 -.-> N11
    N2 -.-> N11
    N2 -.-> N12
    N2 -.-> N13
    N3 --> N14
    N4 --> N14
    N0 -.-> N15
    N7 --> N15
    N0 -.-> N16
    N9 --> N16
    N5 --> N16
    N0 -.-> N17
    N10 --> N17
    N11 --> N17
    N12 --> N17
    N13 --> N17
    N7 --> N17
    N0 -.-> N18
    N16 --> N18
    N0 -.-> N19
    N17 --> N19
    N15 --> N19
    N14 --> N19
    N0 -.-> N20
    N8 --> N20
    N18 --> N20
    N0 -.-> N21
    N20 --> N21
    N6 --> N21
    N0 -.-> N22
    N19 --> N22
    N21 --> N22
    classDef target stroke-width:3px
```

## Lean 任务

- `injection` ← 无待完成的上游任务
- `asymptotic-bridge` ← 无待完成的上游任务
- `large-blocks` ← 无待完成的上游任务
- `upper-exponent` ← 无待完成的上游任务
- `exact-bound` ← injection
- `encode-profiles` ← large-blocks
- `erdos-732` ← injection, exact-bound, asymptotic-bridge
- `upper-bound` ← large-blocks, encode-profiles, upper-exponent
- `two-sided` ← injection, exact-bound, asymptotic-bridge, erdos-732, large-blocks, encode-profiles, upper-exponent, upper-bound
