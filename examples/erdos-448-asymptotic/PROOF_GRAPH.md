# 证明依赖图

Erdős #448 · 尾部指数与极限概率测度

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["strict-uniform · reference"]
    N2["low-uniform · reference"]
    N3["event-eq · reference"]
    N4["grid-lower · reference"]
    N5["smooth-level-density · reference"]
    N6["splitaverage-mixing · reference"]
    N7["all-collision-count · reference"]
    N8["level-density · reference"]
    N9["order · lemma"]
    N10["round · lemma"]
    N11["events · lemma"]
    N12["zero · lemma"]
    N13["loglo · lemma"]
    N14["triangle · lemma"]
    N15["range · lemma"]
    N16["monotone · lemma"]
    N17["sandwich · lemma"]
    N18["weak · lemma"]
    N19["shift · lemma"]
    N20["shifted · lemma"]
    N21["power · theorem"]:::target
    N22["at-zero · lemma"]
    N23["law-high · lemma"]
    N24["collision · lemma"]
    N25["positive · lemma"]
    N26["loghi · lemma"]
    N27["law-ends · lemma"]
    N28["approx · lemma"]
    N29["positive-cdf · lemma"]
    N30["limit · lemma"]
    N31["point · lemma"]
    N32["sharp · lemma"]
    N33["et · theorem"]:::target
    N34["strict-lower · theorem"]:::target
    N35["weak-upper · theorem"]:::target
    N36["weak-lower · theorem"]:::target
    N37["distribution · theorem"]:::target
    N38["exception · theorem"]:::target
    N39["right · lemma"]
    N40["law-at · lemma"]
    N41["interval · theorem"]:::target
    N42["law-exp · lemma"]
    N43["bracket · theorem"]:::target
    N44["dense · lemma"]
    N45["measure · theorem"]:::target
    N46["strict · lemma"]
    N47["unique · theorem"]:::target
    N48["common · theorem"]:::target
    N49["bounds · theorem"]:::target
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
    N9 --> N16
    N0 -.-> N17
    N9 --> N17
    N11 --> N17
    N0 -.-> N18
    N2 --> N18
    N12 --> N18
    N11 --> N18
    N9 --> N18
    N0 -.-> N19
    N12 --> N19
    N0 -.-> N20
    N12 --> N20
    N11 --> N20
    N9 --> N20
    N0 -.-> N21
    N10 --> N21
    N16 --> N21
    N4 --> N21
    N0 -.-> N22
    N18 --> N22
    N17 --> N22
    N15 --> N22
    N0 -.-> N23
    N18 --> N23
    N17 --> N23
    N15 --> N23
    N0 -.-> N24
    N19 --> N24
    N7 --> N24
    N0 -.-> N25
    N21 --> N25
    N16 --> N25
    N0 -.-> N26
    N21 --> N26
    N0 -.-> N27
    N15 --> N27
    N22 --> N27
    N0 -.-> N28
    N14 --> N28
    N24 --> N28
    N5 --> N28
    N6 --> N28
    N0 -.-> N29
    N25 --> N29
    N17 --> N29
    N0 -.-> N30
    N18 --> N30
    N25 --> N30
    N13 --> N30
    N26 --> N30
    N0 -.-> N31
    N8 --> N31
    N28 --> N31
    N0 -.-> N32
    N1 --> N32
    N20 --> N32
    N17 --> N32
    N9 --> N32
    N29 --> N32
    N15 --> N32
    N0 -.-> N33
    N30 --> N33
    N17 --> N33
    N0 -.-> N34
    N30 --> N34
    N17 --> N34
    N0 -.-> N35
    N30 --> N35
    N17 --> N35
    N0 -.-> N36
    N30 --> N36
    N17 --> N36
    N0 -.-> N37
    N15 --> N37
    N31 --> N37
    N0 -.-> N38
    N15 --> N38
    N31 --> N38
    N0 -.-> N39
    N15 --> N39
    N31 --> N39
    N9 --> N39
    N0 -.-> N40
    N15 --> N40
    N31 --> N40
    N0 -.-> N41
    N33 --> N41
    N3 --> N41
    N0 -.-> N42
    N13 --> N42
    N26 --> N42
    N23 --> N42
    N39 --> N42
    N29 --> N42
    N17 --> N42
    N15 --> N42
    N0 -.-> N43
    N20 --> N43
    N15 --> N43
    N17 --> N43
    N39 --> N43
    N0 -.-> N44
    N40 --> N44
    N0 -.-> N45
    N40 --> N45
    N27 --> N45
    N29 --> N45
    N42 --> N45
    N15 --> N45
    N0 -.-> N46
    N43 --> N46
    N9 --> N46
    N0 -.-> N47
    N44 --> N47
    N45 --> N47
    N0 -.-> N48
    N46 --> N48
    N40 --> N48
    N0 -.-> N49
    N44 --> N49
    N32 --> N49
    N46 --> N49
    N42 --> N49
    classDef target stroke-width:3px
```

## Lean 任务

- `order` ← 无待完成的上游任务
- `round` ← 无待完成的上游任务
- `zero` ← 无待完成的上游任务
- `ends` ← 无待完成的上游任务
- `events` ← order
- `power` ← order, round
- `shift` ← zero
- `weak` ← order, events, zero
- `log` ← order, round, power
- `approx` ← zero, shift
- `origin` ← order, round, power, events, zero, weak, ends
- `limit` ← order, round, power, events, zero, weak, log
- `at` ← zero, shift, approx, ends
- `law-ends` ← order, events, zero, weak, ends, origin
- `tail` ← order, round, power, events, zero, weak, log, limit
- `right` ← order, zero, shift, approx, ends, at
- `law-high` ← order, round, power, events, zero, weak, log, shift, approx, ends, at, origin, right
- `shifted` ← order, events, zero, shift, approx, ends, at, right
- `identify` ← zero, shift, approx, ends, at, right
- `measure` ← order, round, power, events, zero, weak, log, shift, approx, ends, at, origin, right, law-ends, law-high
- `common` ← order, events, zero, shift, approx, ends, at, right, shifted
- `sharp` ← order, round, power, events, zero, ends, origin, shifted
- `unique` ← order, round, power, events, zero, weak, log, shift, approx, ends, at, origin, right, law-ends, law-high, measure, shifted, common, sharp, identify
