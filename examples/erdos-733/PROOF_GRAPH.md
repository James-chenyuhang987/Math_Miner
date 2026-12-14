# 证明依赖图

Erdős #733 · 线相容序列的计数上界

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["line-profile · definition"]
    N1["planar-drawing · reference"]
    N2["dyadic-scale · definition"]
    N3["rich-dichotomy · lemma"]
    N4["bucket-encoding · lemma"]
    N5["binomial-exponent · lemma"]
    N6["bucket-envelope · lemma"]
    N7["geometric-sums · lemma"]
    N8["rich-family · lemma"]
    N9["stars-bars · lemma"]
    N10["bucket-product · lemma"]
    N11["rich-lines · theorem"]:::target
    N12["bucket-cap · lemma"]
    N13["profile-count · lemma"]
    N14["explicit-count · lemma"]
    N15["exponential-upper · theorem"]:::target
    N16["line-profile-upper · theorem"]:::target
    N1 --> N3
    N2 -.-> N4
    N2 -.-> N5
    N2 -.-> N6
    N2 -.-> N7
    N0 -.-> N8
    N3 --> N8
    N4 --> N9
    N5 --> N10
    N6 --> N10
    N7 --> N10
    N0 -.-> N11
    N8 --> N11
    N2 -.-> N12
    N0 -.-> N12
    N8 --> N12
    N0 -.-> N13
    N9 --> N13
    N0 -.-> N14
    N12 --> N14
    N13 --> N14
    N10 --> N14
    N0 -.-> N15
    N14 --> N15
    N0 -.-> N16
    N15 --> N16
    classDef target stroke-width:3px
```

## Lean 任务

- `rich-dichotomy` ← 无待完成的上游任务
- `bucket-encoding` ← 无待完成的上游任务
- `binomial-exponent` ← 无待完成的上游任务
- `bucket-envelope` ← 无待完成的上游任务
- `geometric-sums` ← 无待完成的上游任务
- `rich-lines` ← rich-dichotomy
- `profile-count` ← bucket-encoding
- `bucket-product` ← binomial-exponent, bucket-envelope, geometric-sums
- `bucket-cap` ← rich-dichotomy, rich-lines
- `line-profile-upper` ← rich-dichotomy, rich-lines, bucket-cap, bucket-encoding, profile-count, binomial-exponent, bucket-envelope, geometric-sums, bucket-product
