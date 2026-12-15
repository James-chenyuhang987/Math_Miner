# 证明依赖图

Erdős #745 · 临界分量序列的紧性与可求和指数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["antitone-rank · reference"]
    N2["rank-bound · reference"]
    N3["scale-rpow · reference"]
    N4["uniform-full · reference"]
    N5["room · reference"]
    N6["fixed-profile · reference"]
    N7["fixed-simultaneous · reference"]
    N8["independent-simultaneous · reference"]
    N9["independent-profile · reference"]
    N10["card-graphs · reference"]
    N11["u-mono · reference"]
    N12["u-inter · reference"]
    N13["path-apply · theorem"]:::target
    N14["weight-series · lemma"]
    N15["compact-domination · theorem"]:::target
    N16["measurable-path · lemma"]
    N17["central-layer · lemma"]
    N18["harmonic-real · lemma"]
    N19["coord-continuous · lemma"]
    N20["separable · lemma"]
    N21["pass-closed · lemma"]
    N22["layer-apply · lemma"]
    N23["coord-nonneg · lemma"]
    N24["box-compact · lemma"]
    N25["transfer-good · lemma"]
    N26["coord-compare · lemma"]
    N27["weight-power · lemma"]
    N28["large-box · lemma"]
    N29["first-ranks · lemma"]
    N30["norm-threshold · lemma"]
    N31["summability-index · lemma"]
    N32["bound-independent · lemma"]
    N33["endpoint-power · lemma"]
    N34["decreasing · lemma"]
    N35["escape-independent · theorem"]:::target
    N36["escape-fixed · theorem"]:::target
    N37["compact-both · theorem"]:::target
    N38["joint-good · lemma"]
    N39["not-tight · lemma"]
    N40["tight · lemma"]
    N41["endpoint-order · theorem"]:::target
    N42["limit-box · lemma"]
    N43["tight-two · theorem"]:::target
    N44["law-compact · theorem"]:::target
    N45["layers-compact · theorem"]:::target
    N46["tight-iff · theorem"]:::target
    N47["layers-iff · theorem"]:::target
    N48["limit-envelope · theorem"]:::target
    N49["subsequence · lemma"]
    N50["limit-index · theorem"]:::target
    N51["critical-two · theorem"]:::target
    N52["no-limit · lemma"]
    N53["subseq-iff · theorem"]:::target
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
    N10 --> N22
    N0 -.-> N23
    N13 --> N23
    N0 -.-> N24
    N15 --> N24
    N14 --> N24
    N0 -.-> N25
    N16 --> N25
    N22 --> N25
    N11 --> N25
    N0 -.-> N26
    N23 --> N26
    N13 --> N26
    N3 --> N26
    N0 -.-> N27
    N23 --> N27
    N0 -.-> N28
    N26 --> N28
    N13 --> N28
    N23 --> N28
    N2 --> N28
    N0 -.-> N29
    N26 --> N29
    N0 -.-> N30
    N27 --> N30
    N0 -.-> N31
    N23 --> N31
    N27 --> N31
    N14 --> N31
    N0 -.-> N32
    N9 --> N32
    N28 --> N32
    N23 --> N32
    N6 --> N32
    N11 --> N32
    N4 --> N32
    N0 -.-> N33
    N18 --> N33
    N13 --> N33
    N29 --> N33
    N27 --> N33
    N0 -.-> N34
    N1 --> N34
    N23 --> N34
    N13 --> N34
    N29 --> N34
    N0 -.-> N35
    N29 --> N35
    N8 --> N35
    N30 --> N35
    N0 -.-> N36
    N29 --> N36
    N7 --> N36
    N30 --> N36
    N5 --> N36
    N11 --> N36
    N0 -.-> N37
    N32 --> N37
    N24 --> N37
    N11 --> N37
    N0 -.-> N38
    N32 --> N38
    N7 --> N38
    N8 --> N38
    N5 --> N38
    N12 --> N38
    N11 --> N38
    N23 --> N38
    N0 -.-> N39
    N35 --> N39
    N16 --> N39
    N17 --> N39
    N36 --> N39
    N22 --> N39
    N11 --> N39
    N0 -.-> N40
    N37 --> N40
    N16 --> N40
    N22 --> N40
    N0 -.-> N41
    N33 --> N41
    N38 --> N41
    N25 --> N41
    N0 -.-> N42
    N19 --> N42
    N34 --> N42
    N38 --> N42
    N21 --> N42
    N25 --> N42
    N0 -.-> N43
    N40 --> N43
    N0 -.-> N44
    N40 --> N44
    N0 -.-> N45
    N40 --> N45
    N0 -.-> N46
    N39 --> N46
    N40 --> N46
    N0 -.-> N47
    N39 --> N47
    N40 --> N47
    N0 -.-> N48
    N19 --> N48
    N42 --> N48
    N0 -.-> N49
    N44 --> N49
    N45 --> N49
    N20 --> N49
    N0 -.-> N50
    N48 --> N50
    N31 --> N50
    N0 -.-> N51
    N16 --> N51
    N48 --> N51
    N49 --> N51
    N0 -.-> N52
    N50 --> N52
    N0 -.-> N53
    N52 --> N53
    N49 --> N53
    classDef target stroke-width:3px
```

## Lean 任务

- `coordinates` ← 无待完成的上游任务
- `series` ← 无待完成的上游任务
- `measure` ← 无待完成的上游任务
- `layer` ← 无待完成的上游任务
- `separable` ← 无待完成的上游任务
- `portmanteau` ← 无待完成的上游任务
- `boxes` ← coordinates
- `harmonic` ← coordinates
- `quarter` ← coordinates
- `compact` ← series
- `transfer` ← measure, layer
- `uniform` ← coordinates, boxes
- `escape` ← coordinates, harmonic, quarter
- `log` ← coordinates, harmonic, quarter
- `prefix` ← coordinates, quarter
- `common` ← coordinates, boxes, series, compact, uniform
- `both` ← coordinates, boxes, uniform
- `negative` ← coordinates, measure, layer, harmonic, quarter, escape
- `tight` ← coordinates, boxes, series, compact, uniform, common, measure, layer
- `rate` ← coordinates, boxes, uniform, measure, layer, harmonic, quarter, log, both, transfer
- `limit` ← coordinates, boxes, uniform, measure, layer, quarter, both, transfer, prefix, portmanteau
- `closure` ← coordinates, boxes, series, compact, uniform, common, measure, layer, tight
- `threshold` ← coordinates, boxes, series, compact, uniform, common, measure, layer, tight, harmonic, quarter, escape, negative
- `index` ← coordinates, boxes, series, uniform, measure, layer, harmonic, quarter, both, transfer, prefix, portmanteau, limit
- `subsequence` ← coordinates, boxes, series, compact, uniform, common, measure, layer, tight, closure, separable
- `criterion` ← coordinates, boxes, series, compact, uniform, common, measure, layer, tight, closure, harmonic, quarter, both, transfer, prefix, separable, subsequence, portmanteau, limit, index
- `hilbert` ← coordinates, boxes, series, compact, uniform, common, measure, layer, tight, closure, quarter, both, transfer, prefix, separable, subsequence, portmanteau, limit
