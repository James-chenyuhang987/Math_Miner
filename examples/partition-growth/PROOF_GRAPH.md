# 证明依赖图

Erdős 1942 · 整数分拆的递推与对数渐近

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["p-zero · theorem"]:::target
    N2["one-le · theorem"]:::target
    N3["add-up · lemma"]
    N4["count-cost · lemma"]
    N5["beta-pos · lemma"]
    N6["geometric · lemma"]
    N7["geom-upper · theorem"]:::target
    N8["geom-lower · lemma"]
    N9["term-nonneg · lemma"]
    N10["sqrt-gap · lemma"]
    N11["tail-term · lemma"]
    N12["limit-rows · lemma"]
    N13["parts-bound · lemma"]
    N14["deletion · theorem"]:::target
    N15["basel · lemma"]
    N16["term-upper · lemma"]
    N17["weighted-mono · lemma"]
    N18["small-term · lemma"]
    N19["slice · lemma"]
    N20["cutoff · lemma"]
    N21["row-upper · lemma"]
    N22["discounted-row · lemma"]
    N23["nat-recurrence · theorem"]:::target
    N24["mass-upper · lemma"]
    N25["mass-strict · lemma"]
    N26["row-lower · lemma"]
    N27["recurrence · lemma"]
    N28["mass-lower · theorem"]:::target
    N29["normalize · lemma"]
    N30["subsolution · lemma"]
    N31["p-upper · lemma"]
    N32["p-lower · lemma"]
    N33["strict-upper · theorem"]:::target
    N34["log-upper · lemma"]
    N35["exponential-lower · lemma"]
    N36["strict-lower · theorem"]:::target
    N37["eventually-log · lemma"]
    N38["log-limit · theorem"]:::target
    N39["log-asymptotic · theorem"]:::target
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
    N4 --> N13
    N0 -.-> N14
    N4 --> N14
    N0 -.-> N15
    N5 --> N15
    N0 -.-> N16
    N5 --> N16
    N0 -.-> N17
    N9 --> N17
    N0 -.-> N18
    N10 --> N18
    N0 -.-> N19
    N4 --> N19
    N14 --> N19
    N13 --> N19
    N0 -.-> N20
    N15 --> N20
    N0 -.-> N21
    N5 --> N21
    N7 --> N21
    N6 --> N21
    N9 --> N21
    N16 --> N21
    N0 -.-> N22
    N6 --> N22
    N18 --> N22
    N11 --> N22
    N9 --> N22
    N0 -.-> N23
    N3 --> N23
    N19 --> N23
    N0 -.-> N24
    N15 --> N24
    N5 --> N24
    N21 --> N24
    N0 -.-> N25
    N15 --> N25
    N5 --> N25
    N21 --> N25
    N0 -.-> N26
    N22 --> N26
    N8 --> N26
    N7 --> N26
    N0 -.-> N27
    N23 --> N27
    N0 -.-> N28
    N20 --> N28
    N12 --> N28
    N26 --> N28
    N9 --> N28
    N0 -.-> N29
    N27 --> N29
    N0 -.-> N30
    N29 --> N30
    N17 --> N30
    N0 -.-> N31
    N24 --> N31
    N29 --> N31
    N1 --> N31
    N17 --> N31
    N0 -.-> N32
    N28 --> N32
    N2 --> N32
    N30 --> N32
    N0 -.-> N33
    N5 --> N33
    N25 --> N33
    N29 --> N33
    N31 --> N33
    N17 --> N33
    N0 -.-> N34
    N5 --> N34
    N2 --> N34
    N31 --> N34
    N0 -.-> N35
    N5 --> N35
    N2 --> N35
    N32 --> N35
    N0 -.-> N36
    N35 --> N36
    N0 -.-> N37
    N35 --> N37
    N0 -.-> N38
    N37 --> N38
    N34 --> N38
    N0 -.-> N39
    N38 --> N39
    classDef target stroke-width:3px
```

## Lean 任务

- `initial` ← 无待完成的上游任务
- `weights` ← 无待完成的上游任务
- `delete` ← 无待完成的上游任务
- `constants` ← 无待完成的上游任务
- `geometric` ← 无待完成的上游任务
- `upper-kernel` ← 无待完成的上游任务
- `lower-kernel` ← 无待完成的上游任务
- `support` ← 无待完成的上游任务
- `main` ← 无待完成的上游任务
- `tail` ← 无待完成的上游任务
- `frequency` ← delete
- `basel` ← constants
- `upper-row` ← constants, geometric, upper-kernel, support
- `discount` ← geometric, upper-kernel, lower-kernel, support, main, tail
- `recurrence` ← weights, delete, frequency
- `finite` ← constants, basel
- `upper-mass` ← constants, basel, geometric, upper-kernel, support, upper-row
- `comparison` ← weights, delete, frequency, recurrence, support
- `lower-mass` ← constants, basel, geometric, upper-kernel, lower-kernel, support, main, tail, discount, finite
- `subsolution` ← weights, delete, frequency, recurrence, support, comparison
- `upper` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, support, upper-row, upper-mass, comparison
- `lower` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, lower-kernel, support, comparison, subsolution, main, tail, discount, finite, lower-mass
- `strict` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, support, upper-row, upper-mass, comparison, upper
- `general` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, lower-kernel, support, comparison, subsolution, main, tail, discount, finite, lower-mass, lower
- `logs` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, lower-kernel, support, upper-row, upper-mass, comparison, subsolution, upper, main, tail, discount, finite, lower-mass, lower, general
- `limit` ← initial, weights, delete, frequency, recurrence, constants, basel, geometric, upper-kernel, lower-kernel, support, upper-row, upper-mass, comparison, subsolution, upper, main, tail, discount, finite, lower-mass, lower, general, logs
