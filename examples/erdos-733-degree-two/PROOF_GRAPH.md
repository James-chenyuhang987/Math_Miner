# 证明依赖图

Erdős #733 · 每点至多属于两条大直线时的精确增长常数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["strip-height · reference"]
    N2["strip-sum · reference"]
    N3["range-zero · reference"]
    N4["strip-card · reference"]
    N5["zero-strip · reference"]
    N6["strip-bound · reference"]
    N7["pair-count · reference"]
    N8["sandwich · reference"]
    N9["upper · reference"]
    N10["part-log-limit · reference"]
    N11["part-one-le · reference"]
    N12["bound · reference"]
    N13["bracket · reference"]
    N14["log-ratio-eq · reference"]
    N15["pencil-limit · reference"]
    N16["height-le · lemma"]
    N17["jump · lemma"]
    N18["cost-square · theorem"]:::target
    N19["height-anti · lemma"]
    N20["card-weight · lemma"]
    N21["split-tags · lemma"]
    N22["side-le · lemma"]
    N23["unmod · lemma"]
    N24["key-count · lemma"]
    N25["shift-height · lemma"]
    N26["main-cost · lemma"]
    N27["shift-back · lemma"]
    N28["large-fiber · lemma"]
    N29["log-cost · theorem"]:::target
    N30["budget-scale · lemma"]
    N31["allowance-strict · lemma"]
    N32["improved · theorem"]:::target
    N33["evaluate · lemma"]
    N34["columns-step · lemma"]
    N35["rate-compare · lemma"]
    N36["growth-scale · lemma"]
    N37["upper-scale · lemma"]
    N38["square-side · lemma"]
    N39["head-max · lemma"]
    N40["arm-bounds · lemma"]
    N41["high-bound · lemma"]
    N42["aligned · lemma"]
    N43["discern · lemma"]
    N44["columns-sum · lemma"]
    N45["lower-scale · lemma"]
    N46["split-square · theorem"]:::target
    N47["column-recovery · lemma"]
    N48["afford · lemma"]
    N49["high-inj · lemma"]
    N50["dominance · theorem"]:::target
    N51["tag-mass · theorem"]:::target
    N52["columns-inj · theorem"]:::target
    N53["high-big · lemma"]
    N54["recover-tags · theorem"]:::target
    N55["pair-inj · lemma"]
    N56["fiber-design · lemma"]
    N57["double-family · theorem"]:::target
    N58["finite-bound · theorem"]:::target
    N59["log-estimate · lemma"]
    N60["lower-eventually · theorem"]:::target
    N61["exact-limit · lemma"]
    N62["full-growth · theorem"]:::target
    N63["full-bound · lemma"]
    N64["ratio-gap · theorem"]:::target
    N65["value · theorem"]:::target
    N66["full-not-pencil · theorem"]:::target
    N67["value-bound · theorem"]:::target
    N68["ratio-not-zero · theorem"]:::target
    N69["gap-positive · theorem"]:::target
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
    N0 -.-> N22
    N0 -.-> N23
    N0 -.-> N24
    N0 -.-> N25
    N0 -.-> N26
    N0 -.-> N27
    N0 -.-> N28
    N0 -.-> N29
    N0 -.-> N30
    N0 -.-> N31
    N0 -.-> N32
    N0 -.-> N33
    N0 -.-> N34
    N3 --> N34
    N1 --> N34
    N0 -.-> N35
    N8 --> N35
    N0 -.-> N36
    N10 --> N36
    N0 -.-> N37
    N10 --> N37
    N0 -.-> N38
    N16 --> N38
    N17 --> N38
    N0 -.-> N39
    N19 --> N39
    N0 -.-> N40
    N20 --> N40
    N18 --> N40
    N0 -.-> N41
    N20 --> N41
    N0 -.-> N42
    N16 --> N42
    N22 --> N42
    N23 --> N42
    N0 -.-> N43
    N27 --> N43
    N0 -.-> N44
    N34 --> N44
    N6 --> N44
    N2 --> N44
    N5 --> N44
    N0 -.-> N45
    N30 --> N45
    N36 --> N45
    N29 --> N45
    N0 -.-> N46
    N38 --> N46
    N0 -.-> N47
    N34 --> N47
    N39 --> N47
    N6 --> N47
    N4 --> N47
    N0 -.-> N48
    N41 --> N48
    N26 --> N48
    N22 --> N48
    N0 -.-> N49
    N42 --> N49
    N0 -.-> N50
    N42 --> N50
    N19 --> N50
    N25 --> N50
    N22 --> N50
    N0 -.-> N51
    N40 --> N51
    N44 --> N51
    N18 --> N51
    N16 --> N51
    N0 -.-> N52
    N47 --> N52
    N4 --> N52
    N0 -.-> N53
    N47 --> N53
    N0 -.-> N54
    N40 --> N54
    N52 --> N54
    N21 --> N54
    N0 -.-> N55
    N43 --> N55
    N53 --> N55
    N49 --> N55
    N0 -.-> N56
    N42 --> N56
    N24 --> N56
    N28 --> N56
    N54 --> N56
    N46 --> N56
    N51 --> N56
    N0 -.-> N57
    N48 --> N57
    N50 --> N57
    N7 --> N57
    N55 --> N57
    N0 -.-> N58
    N57 --> N58
    N56 --> N58
    N0 -.-> N59
    N58 --> N59
    N11 --> N59
    N8 --> N59
    N0 -.-> N60
    N31 --> N60
    N13 --> N60
    N59 --> N60
    N45 --> N60
    N0 -.-> N61
    N60 --> N61
    N8 --> N61
    N9 --> N61
    N37 --> N61
    N0 -.-> N62
    N60 --> N62
    N35 --> N62
    N8 --> N62
    N0 -.-> N63
    N12 --> N63
    N61 --> N63
    N35 --> N63
    N0 -.-> N64
    N12 --> N64
    N61 --> N64
    N14 --> N64
    N15 --> N64
    N35 --> N64
    N0 -.-> N65
    N33 --> N65
    N61 --> N65
    N0 -.-> N66
    N63 --> N66
    N32 --> N66
    N0 -.-> N67
    N33 --> N67
    N63 --> N67
    N0 -.-> N68
    N32 --> N68
    N64 --> N68
    N0 -.-> N69
    N33 --> N69
    N64 --> N69
    classDef target stroke-width:3px
```

## Lean 任务

- `side` ← 无待完成的上游任务
- `columns` ← 无待完成的上游任务
- `key` ← 无待完成的上游任务
- `loss` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `square` ← side
- `recover` ← columns
- `align` ← side, key
- `mass` ← side, square, columns
- `decode` ← columns, recover
- `compare` ← side, columns, key, align
- `parity` ← square, columns, recover, mass
- `cost` ← mass, key
- `group` ← side, square, columns, recover, mass, parity, key, align
- `pair` ← side, columns, recover, mass, key, align, compare, cost, decode
- `finite` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group
- `estimate` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale
- `lower` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate
- `upper` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower
- `full` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower, upper
- `growth` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower, upper, full
- `ratio` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower, upper, full
- `constant` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower, upper, full
- `numeric` ← side, square, columns, recover, mass, parity, key, align, compare, cost, decode, pair, group, finite, loss, scale, estimate, lower, upper, full, ratio, constant
