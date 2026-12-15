# 证明依赖图

Erdős #732 · 块相容列表计数的精确首项常数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["meet · reference"]
    N2["projective · reference"]
    N3["extend · reference"]
    N4["partitions · reference"]
    N5["theta · reference"]
    N6["power · reference"]
    N7["degrees · lemma"]
    N8["moment · lemma"]
    N9["remove-quadratic · lemma"]
    N10["weight · lemma"]
    N11["base-positive · lemma"]
    N12["symbol-inj · lemma"]
    N13["symbol-min · lemma"]
    N14["quotient-cost · lemma"]
    N15["packet-weight · lemma"]
    N16["pad · lemma"]
    N17["radix-count · theorem"]:::target
    N18["round-bound · lemma"]
    N19["root-infty · lemma"]
    N20["swallow · lemma"]
    N21["scale-prime · lemma"]
    N22["from-prime · theorem"]:::target
    N23["square-mass · theorem"]:::target
    N24["excess-mass · theorem"]:::target
    N25["packet-count · lemma"]
    N26["radix-exp · lemma"]
    N27["short-interval · theorem"]:::target
    N28["budget · theorem"]:::target
    N29["plane-scale · theorem"]:::target
    N30["encoded · theorem"]:::target
    N31["linear-lower · theorem"]:::target
    N32["explicit · theorem"]:::target
    N33["below · theorem"]:::target
    N34["linear-upper · theorem"]:::target
    N35["above · theorem"]:::target
    N36["exact-constant · theorem"]:::target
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
    N0 -.-> N19
    N0 -.-> N20
    N0 -.-> N21
    N5 --> N21
    N0 -.-> N22
    N3 --> N22
    N6 --> N22
    N2 --> N22
    N0 -.-> N23
    N7 --> N23
    N8 --> N23
    N0 -.-> N24
    N7 --> N24
    N1 --> N24
    N8 --> N24
    N9 --> N24
    N0 -.-> N25
    N12 --> N25
    N0 -.-> N26
    N17 --> N26
    N0 -.-> N27
    N21 --> N27
    N0 -.-> N28
    N24 --> N28
    N15 --> N28
    N14 --> N28
    N23 --> N28
    N10 --> N28
    N0 -.-> N29
    N19 --> N29
    N27 --> N29
    N0 -.-> N30
    N11 --> N30
    N28 --> N30
    N25 --> N30
    N16 --> N30
    N13 --> N30
    N0 -.-> N31
    N22 --> N31
    N29 --> N31
    N0 -.-> N32
    N30 --> N32
    N4 --> N32
    N26 --> N32
    N0 -.-> N33
    N31 --> N33
    N20 --> N33
    N0 -.-> N34
    N32 --> N34
    N18 --> N34
    N0 -.-> N35
    N34 --> N35
    N20 --> N35
    N0 -.-> N36
    N35 --> N36
    N33 --> N36
    classDef target stroke-width:3px
```

## Lean 任务

- `moments` ← 无待完成的上游任务
- `multiplicity` ← 无待完成的上游任务
- `alphabet` ← 无待完成的上游任务
- `cost` ← 无待完成的上游任务
- `padding` ← 无待完成的上游任务
- `radix` ← 无待完成的上游任务
- `primes` ← 无待完成的上游任务
- `transfer` ← 无待完成的上游任务
- `absorb` ← 无待完成的上游任务
- `squares` ← moments
- `overflow` ← moments
- `packet` ← alphabet
- `interval` ← primes
- `budget` ← moments, squares, overflow, multiplicity, cost, packet
- `plane` ← primes, interval
- `code` ← moments, squares, overflow, multiplicity, alphabet, cost, packet, budget, padding
- `lower` ← primes, interval, plane, transfer
- `bound` ← moments, squares, overflow, multiplicity, alphabet, cost, packet, budget, padding, code, radix
- `below` ← primes, interval, plane, transfer, lower, absorb
- `round` ← moments, squares, overflow, multiplicity, alphabet, cost, packet, budget, padding, code, radix, bound
- `above` ← moments, squares, overflow, multiplicity, alphabet, cost, packet, budget, padding, code, radix, bound, round, absorb
- `limit` ← moments, squares, overflow, multiplicity, alphabet, cost, packet, budget, padding, code, radix, bound, round, primes, interval, plane, transfer, lower, absorb, below, above
