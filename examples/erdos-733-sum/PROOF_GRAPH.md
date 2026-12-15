# 证明依赖图

Erdős #733 · 平移拼接与需要大量例外点的列表数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["finite-both · reference"]
    N3["meet-finite · reference"]
    N4["recover · reference"]
    N5["graph-fiber · reference"]
    N6["separating · reference"]
    N7["subset-lists · reference"]
    N8["sandwich · reference"]
    N9["core-inj · reference"]
    N10["split-core · reference"]
    N11["pair-total · reference"]
    N12["value · reference"]
    N13["place · reference"]
    N14["mass-upper · reference"]
    N15["grid-mass · reference"]
    N16["threshold-bounds · reference"]
    N17["threshold-scale · reference"]
    N18["shift-mem · lemma"]
    N19["path-inj · lemma"]
    N20["path-neg · lemma"]
    N21["free · lemma"]
    N22["union-count · lemma"]
    N23["core-realized · lemma"]
    N24["weigh · lemma"]
    N25["div-scale · theorem"]:::target
    N26["unique · theorem"]:::target
    N27["cancel · theorem"]:::target
    N28["core-sum · lemma"]
    N29["twos · lemma"]
    N30["g-scale · theorem"]:::target
    N31["large-profile · lemma"]
    N32["undo · lemma"]
    N33["shift-count · theorem"]:::target
    N34["fiber-small · lemma"]
    N35["combine · lemma"]
    N36["mass-add · theorem"]:::target
    N37["ordinary-count · theorem"]:::target
    N38["quarter-rate · theorem"]:::target
    N39["inverse · lemma"]
    N40["finite-forbidden · lemma"]
    N41["complete · theorem"]:::target
    N42["shift-inj · lemma"]
    N43["unshift-count · lemma"]
    N44["move · lemma"]
    N45["translate-apart · theorem"]:::target
    N46["adjoin · theorem"]:::target
    N47["inject-grid · theorem"]:::target
    N48["boost · lemma"]
    N49["every-list · theorem"]:::target
    N50["transfer · theorem"]:::target
    N51["quarter · theorem"]:::target
    N52["quarter-eventually · theorem"]:::target
    N53["abundant · theorem"]:::target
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
    N9 --> N26
    N0 -.-> N27
    N9 --> N27
    N0 -.-> N28
    N10 --> N28
    N0 -.-> N29
    N11 --> N29
    N10 --> N29
    N0 -.-> N30
    N12 --> N30
    N0 -.-> N31
    N1 --> N31
    N15 --> N31
    N13 --> N31
    N0 -.-> N32
    N18 --> N32
    N0 -.-> N33
    N18 --> N33
    N0 -.-> N34
    N5 --> N34
    N3 --> N34
    N19 --> N34
    N0 -.-> N35
    N22 --> N35
    N0 -.-> N36
    N28 --> N36
    N0 -.-> N37
    N29 --> N37
    N24 --> N37
    N0 -.-> N38
    N25 --> N38
    N30 --> N38
    N0 -.-> N39
    N18 --> N39
    N32 --> N39
    N0 -.-> N40
    N1 --> N40
    N34 --> N40
    N0 -.-> N41
    N37 --> N41
    N10 --> N41
    N0 -.-> N42
    N39 --> N42
    N0 -.-> N43
    N39 --> N43
    N33 --> N43
    N0 -.-> N44
    N39 --> N44
    N33 --> N44
    N42 --> N44
    N43 --> N44
    N0 -.-> N45
    N40 --> N45
    N21 --> N45
    N19 --> N45
    N20 --> N45
    N6 --> N45
    N33 --> N45
    N43 --> N45
    N0 -.-> N46
    N1 --> N46
    N35 --> N46
    N23 --> N46
    N44 --> N46
    N4 --> N46
    N45 --> N46
    N0 -.-> N47
    N46 --> N47
    N27 --> N47
    N2 --> N47
    N31 --> N47
    N36 --> N47
    N14 --> N47
    N0 -.-> N48
    N47 --> N48
    N7 --> N48
    N0 -.-> N49
    N47 --> N49
    N0 -.-> N50
    N48 --> N50
    N0 -.-> N51
    N49 --> N51
    N0 -.-> N52
    N51 --> N52
    N16 --> N52
    N17 --> N52
    N0 -.-> N53
    N52 --> N53
    N38 --> N53
    N8 --> N53
    classDef target stroke-width:3px
```

## Lean 任务

- `shift` ← 无待完成的上游任务
- `avoid` ← 无待完成的上游任务
- `combine` ← 无待完成的上游任务
- `recover` ← 无待完成的上游任务
- `pairs` ← 无待完成的上游任务
- `mass` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `counts` ← shift
- `ordinary` ← pairs
- `apart` ← shift, counts, avoid
- `sum` ← shift, counts, avoid, apart, combine
- `grid` ← shift, counts, avoid, apart, combine, sum, recover, mass
- `high` ← shift, counts, avoid, apart, combine, sum, recover, mass, grid
- `all` ← shift, counts, avoid, apart, combine, sum, recover, mass, grid
- `uniform` ← shift, counts, avoid, apart, combine, sum, recover, mass, grid, all
- `rate` ← shift, counts, avoid, apart, combine, sum, recover, mass, grid, all, uniform, scale
