# 证明依赖图

Erdős #664 · 完整设计的对数除以二重对数下界

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["pg-size · reference"]
    N2["belongs · reference"]
    N3["join-line · reference"]
    N4["line-size · reference"]
    N5["sum-lines · reference"]
    N6["line-fail · reference"]
    N7["lift-hit · reference"]
    N8["preserve · reference"]
    N9["total-size · reference"]
    N10["from-density · reference"]
    N11["relabel · reference"]
    N12["adjust · reference"]
    N13["estimate · reference"]
    N14["iterate-boxes · reference"]
    N15["start · lemma"]
    N16["order-large · lemma"]
    N17["z-range · lemma"]
    N18["plane-range · lemma"]
    N19["memory-cap · lemma"]
    N20["tag-size · lemma"]
    N21["mem-hits · lemma"]
    N22["dimensions · lemma"]
    N23["index-limit · lemma"]
    N24["coefficients · lemma"]
    N25["straight · theorem"]:::target
    N26["through · lemma"]
    N27["light-many · theorem"]:::target
    N28["enough · lemma"]
    N29["rate-size · lemma"]
    N30["rate-degree · lemma"]
    N31["plane-steps · lemma"]
    N32["bad-sub · lemma"]
    N33["tag-pair · lemma"]
    N34["tag-neighbors · theorem"]:::target
    N35["plane-log · lemma"]
    N36["small-family · theorem"]:::target
    N37["hit-small · theorem"]:::target
    N38["log-count · theorem"]:::target
    N39["log-interval · theorem"]:::target
    N40["errors · theorem"]:::target
    N41["family-error · theorem"]:::target
    N42["select · theorem"]:::target
    N43["build · theorem"]:::target
    N44["witness · theorem"]:::target
    N45["near-full · theorem"]:::target
    N46["fixed · theorem"]:::target
    N47["nie · theorem"]:::target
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
    N2 --> N25
    N3 --> N25
    N0 -.-> N26
    N5 --> N26
    N0 -.-> N27
    N1 --> N27
    N5 --> N27
    N0 -.-> N28
    N16 --> N28
    N0 -.-> N29
    N16 --> N29
    N0 -.-> N30
    N16 --> N30
    N0 -.-> N31
    N18 --> N31
    N0 -.-> N32
    N7 --> N32
    N21 --> N32
    N0 -.-> N33
    N25 --> N33
    N0 -.-> N34
    N26 --> N34
    N0 -.-> N35
    N18 --> N35
    N31 --> N35
    N0 -.-> N36
    N14 --> N36
    N16 --> N36
    N1 --> N36
    N31 --> N36
    N25 --> N36
    N5 --> N36
    N17 --> N36
    N0 -.-> N37
    N32 --> N37
    N13 --> N37
    N27 --> N37
    N16 --> N37
    N30 --> N37
    N29 --> N37
    N34 --> N37
    N33 --> N37
    N20 --> N37
    N0 -.-> N38
    N19 --> N38
    N35 --> N38
    N0 -.-> N39
    N35 --> N39
    N0 -.-> N40
    N28 --> N40
    N38 --> N40
    N0 -.-> N41
    N40 --> N41
    N37 --> N41
    N0 -.-> N42
    N41 --> N42
    N6 --> N42
    N16 --> N42
    N36 --> N42
    N0 -.-> N43
    N10 --> N43
    N4 --> N43
    N1 --> N43
    N8 --> N43
    N11 --> N43
    N42 --> N43
    N15 --> N43
    N9 --> N43
    N0 -.-> N44
    N43 --> N44
    N22 --> N44
    N23 --> N44
    N39 --> N44
    N16 --> N44
    N15 --> N44
    N0 -.-> N45
    N12 --> N45
    N24 --> N45
    N44 --> N45
    N0 -.-> N46
    N45 --> N46
    N0 -.-> N47
    N46 --> N47
    classDef target stroke-width:3px
```

## Lean 任务

- `order` ← 无待完成的上游任务
- `tune` ← 无待完成的上游任务
- `height` ← 无待完成的上游任务
- `geometry` ← 无待完成的上游任务
- `light` ← 无待完成的上游任务
- `filter` ← 无待完成的上游任务
- `dimensions` ← 无待完成的上游任务
- `density` ← 无待完成的上游任务
- `rate` ← order
- `count` ← height
- `logs` ← height
- `family` ← order, tune, height, geometry
- `tags` ← geometry
- `degree` ← geometry
- `errors` ← order, height, count
- `hit` ← order, geometry, light, tags, degree, rate, filter
- `union` ← order, height, count, errors, geometry, light, tags, degree, rate, filter, hit
- `good` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union
- `plane` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union, good
- `witness` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union, good, plane, dimensions, logs
- `strong` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union, good, plane, dimensions, logs, witness, density
- `fixed` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union, good, plane, dimensions, logs, witness, density, strong
- `nie` ← order, tune, height, count, errors, geometry, family, light, tags, degree, rate, filter, hit, union, good, plane, dimensions, logs, witness, density, strong, fixed
