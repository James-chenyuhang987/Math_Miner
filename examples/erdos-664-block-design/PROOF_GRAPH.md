# 证明依赖图

Erdős #664 · 完整设计的任意固定系数反例与显式立方根下界

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["card-pg · reference"]
    N2["mem-linepts · reference"]
    N3["existsunique-line · reference"]
    N4["linepts-card · reference"]
    N5["sum-linepts-inter-card · reference"]
    N6["containerbeta-nonneg · reference"]
    N7["iterated-containers · reference"]
    N8["card-powerset-hit-disjoint · reference"]
    N9["exists-disjoint-light-lines · reference"]
    N10["miss-sub · lemma"]
    N11["plane-exp · lemma"]
    N12["proj-meets · lemma"]
    N13["lift-disjoint · lemma"]
    N14["escape-le · lemma"]
    N15["cap-lower · lemma"]
    N16["cap-step · lemma"]
    N17["scale-large · lemma"]
    N18["root-power · lemma"]
    N19["dense-line · lemma"]
    N20["size-sqrt · lemma"]
    N21["log-plane · lemma"]
    N22["choose-k · lemma"]
    N23["partial-of-balanced · theorem"]:::target
    N24["induced · lemma"]
    N25["miss-count · theorem"]:::target
    N26["samples-hit · theorem"]:::target
    N27["cap-control · theorem"]:::target
    N28["scale-pos · lemma"]
    N29["order-large · lemma"]
    N30["root-lower · lemma"]
    N31["dense-total · theorem"]:::target
    N32["line-error · theorem"]:::target
    N33["bad-union · lemma"]
    N34["control-scaled · lemma"]
    N35["light-floor · lemma"]
    N36["n-lower · lemma"]
    N37["root-order · lemma"]
    N38["digits-bound · lemma"]
    N39["light-cost · lemma"]
    N40["container-ready · lemma"]
    N41["log-order · lemma"]
    N42["steps-bound · lemma"]
    N43["cost-log · lemma"]
    N44["cost-small · lemma"]
    N45["error-log · lemma"]
    N46["error-small · theorem"]:::target
    N47["chosen-points · theorem"]:::target
    N48["prime-design · theorem"]:::target
    N49["witness · theorem"]:::target
    N50["all-density · theorem"]:::target
    N51["no-bound · theorem"]:::target
    N52["cube-bound · theorem"]:::target
    N53["block-design · theorem"]:::target
    N54["no-partial-bound · theorem"]:::target
    N55["erdos-664 · theorem"]:::target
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
    N1 --> N24
    N3 --> N24
    N2 --> N24
    N0 -.-> N25
    N10 --> N25
    N0 -.-> N26
    N8 --> N26
    N9 --> N26
    N13 --> N26
    N12 --> N26
    N0 -.-> N27
    N15 --> N27
    N16 --> N27
    N0 -.-> N28
    N17 --> N28
    N0 -.-> N29
    N17 --> N29
    N0 -.-> N30
    N18 --> N30
    N0 -.-> N31
    N1 --> N31
    N19 --> N31
    N4 --> N31
    N5 --> N31
    N0 -.-> N32
    N1 --> N32
    N4 --> N32
    N25 --> N32
    N11 --> N32
    N0 -.-> N33
    N14 --> N33
    N26 --> N33
    N0 -.-> N34
    N27 --> N34
    N0 -.-> N35
    N29 --> N35
    N17 --> N35
    N0 -.-> N36
    N29 --> N36
    N0 -.-> N37
    N30 --> N37
    N18 --> N37
    N28 --> N37
    N0 -.-> N38
    N6 --> N38
    N34 --> N38
    N29 --> N38
    N18 --> N38
    N17 --> N38
    N28 --> N38
    N0 -.-> N39
    N35 --> N39
    N28 --> N39
    N0 -.-> N40
    N34 --> N40
    N37 --> N40
    N18 --> N40
    N0 -.-> N41
    N29 --> N41
    N37 --> N41
    N18 --> N41
    N0 -.-> N42
    N34 --> N42
    N41 --> N42
    N37 --> N42
    N17 --> N42
    N28 --> N42
    N0 -.-> N43
    N38 --> N43
    N41 --> N43
    N37 --> N43
    N17 --> N43
    N42 --> N43
    N0 -.-> N44
    N43 --> N44
    N30 --> N44
    N37 --> N44
    N0 -.-> N45
    N44 --> N45
    N39 --> N45
    N37 --> N45
    N28 --> N45
    N0 -.-> N46
    N45 --> N46
    N14 --> N46
    N0 -.-> N47
    N33 --> N47
    N40 --> N47
    N46 --> N47
    N7 --> N47
    N32 --> N47
    N29 --> N47
    N0 -.-> N48
    N1 --> N48
    N47 --> N48
    N19 --> N48
    N31 --> N48
    N24 --> N48
    N4 --> N48
    N20 --> N48
    N0 -.-> N49
    N21 --> N49
    N36 --> N49
    N48 --> N49
    N0 -.-> N50
    N22 --> N50
    N49 --> N50
    N0 -.-> N51
    N50 --> N51
    N0 -.-> N52
    N50 --> N52
    N0 -.-> N53
    N51 --> N53
    N0 -.-> N54
    N51 --> N54
    N23 --> N54
    N0 -.-> N55
    N54 --> N55
    classDef target stroke-width:3px
```

## Lean 任务

- `missing` ← 无待完成的上游任务
- `disjoint` ← 无待完成的上游任务
- `escape` ← 无待完成的上游任务
- `cap` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `density` ← 无待完成的上游任务
- `sizes` ← 无待完成的上游任务
- `labels` ← 无待完成的上游任务
- `choose` ← 无待完成的上游任务
- `lines` ← missing
- `union` ← disjoint, escape
- `control` ← cap
- `root` ← scale
- `light` ← scale
- `range` ← scale
- `uniform` ← cap, control
- `logs` ← scale, root
- `ready` ← cap, control, scale, uniform, root
- `digits` ← cap, control, scale, uniform, root
- `steps` ← cap, control, scale, uniform, root, logs
- `cost` ← cap, control, scale, uniform, root, logs, steps, digits
- `error` ← escape, cap, control, scale, uniform, root, logs, steps, digits, cost, light
- `select` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error
- `finite` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels
- `bertrand` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels, finite, range
- `all` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels, finite, range, bertrand, choose
- `fixed` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels, finite, range, bertrand, choose, all
- `quantitative` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels, finite, range, bertrand, choose, all
- `partial` ← missing, lines, disjoint, escape, union, cap, control, scale, uniform, root, ready, logs, steps, digits, cost, light, error, select, density, sizes, labels, finite, range, bertrand, choose, all, fixed
