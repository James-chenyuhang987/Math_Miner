# 证明依赖图

Erdős #664：c=2/5 的部分设计反例

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["plane · definition"]
    N1["thin-lines · lemma"]
    N2["error-decay · lemma"]
    N3["log-thin-lines · lemma"]
    N4["log-error-decay · lemma"]
    N5["independent-sampling · definition"]
    N6["plane-existence · reference"]
    N7["plane-regularity · lemma"]
    N8["row-and-point-tails · reference"]
    N9["independent-hit-product · reference"]
    N10["log-degree-tail · lemma"]
    N11["finite-transversal-union · lemma"]
    N12["incidence-bound · lemma"]
    N13["large-intersection · lemma"]
    N14["log-incidence · lemma"]
    N15["log-averaging · lemma"]
    N16["fixed-transversal · lemma"]
    N17["log-fixed-transversal · lemma"]
    N18["small-transversal · lemma"]
    N19["log-transversal-union · lemma"]
    N20["good-sample · lemma"]
    N21["logarithmic-sampling · lemma"]
    N22["projective-counterexample · lemma"]
    N23["logarithmic-bound · theorem"]:::target
    N24["finite-counterexample · lemma"]
    N25["erdos-664-two-fifths · theorem"]:::target
    N0 -.-> N5
    N0 -.-> N6
    N0 -.-> N7
    N5 -.-> N8
    N5 -.-> N9
    N5 -.-> N10
    N5 -.-> N11
    N0 -.-> N12
    N7 --> N12
    N0 -.-> N13
    N5 -.-> N13
    N7 --> N13
    N0 -.-> N14
    N7 --> N14
    N0 -.-> N15
    N5 -.-> N15
    N7 --> N15
    N5 -.-> N16
    N1 --> N16
    N9 --> N16
    N5 -.-> N17
    N3 --> N17
    N9 --> N17
    N5 -.-> N18
    N16 --> N18
    N0 -.-> N19
    N5 -.-> N19
    N14 --> N19
    N17 --> N19
    N11 --> N19
    N0 -.-> N20
    N5 -.-> N20
    N8 --> N20
    N12 --> N20
    N18 --> N20
    N0 -.-> N21
    N5 -.-> N21
    N7 --> N21
    N8 --> N21
    N10 --> N21
    N19 --> N21
    N4 --> N21
    N0 -.-> N22
    N5 -.-> N22
    N6 --> N22
    N2 --> N22
    N20 --> N22
    N13 --> N22
    N0 -.-> N23
    N6 --> N23
    N21 --> N23
    N15 --> N23
    N22 --> N24
    N7 --> N24
    N24 --> N25
    classDef target stroke-width:3px
```

## Lean 任务

- `plane-regularity` ← 无待完成的上游任务
- `error-decay` ← 无待完成的上游任务
- `logarithmic-degree` ← 无待完成的上游任务
- `logarithmic-rows` ← 无待完成的上游任务
- `logarithmic-error` ← 无待完成的上游任务
- `thin-lines` ← plane-regularity
- `large-intersection` ← plane-regularity
- `logarithmic-transversal` ← plane-regularity, logarithmic-rows
- `transversal-probabilities` ← thin-lines
- `logarithmic-sampling` ← plane-regularity, error-decay, logarithmic-degree, logarithmic-rows, logarithmic-transversal, logarithmic-error
- `good-sample` ← plane-regularity, thin-lines, transversal-probabilities
- `logarithmic-bound` ← plane-regularity, error-decay, logarithmic-degree, logarithmic-rows, logarithmic-transversal, logarithmic-error, logarithmic-sampling
- `counterexample` ← plane-regularity, thin-lines, transversal-probabilities, error-decay, good-sample, large-intersection
- `erdos-664` ← plane-regularity, thin-lines, transversal-probabilities, error-decay, good-sample, large-intersection, counterexample
