# 证明依赖图

Erdős #745 · 全实参数的公共子列与连续分布族

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["transfer · reference"]
    N2["rs-pos · reference"]
    N3["rs-sq · reference"]
    N4["rs-cube · reference"]
    N5["rs-tendsto · reference"]
    N6["near-avg · reference"]
    N7["law-prob · reference"]
    N8["law-compact · reference"]
    N9["layer-prob · reference"]
    N10["separable · reference"]
    N11["subsequence · reference"]
    N12["sequence-map · reference"]
    N13["prefix-limit · reference"]
    N14["exists-limit · reference"]
    N15["remaining-edges · reference"]
    N16["layer-change · reference"]
    N17["fixed-integral · reference"]
    N18["integral-bound · reference"]
    N19["root-error · reference"]
    N20["match-by-tests · reference"]
    N21["test-limit · reference"]
    N22["round-exact · theorem"]:::target
    N23["continuous-of-moving · lemma"]
    N24["uniform-of-moving · lemma"]
    N25["inside-independent · lemma"]
    N26["window-close · lemma"]
    N27["coords-inj · lemma"]
    N28["scale-product · lemma"]
    N29["level-gap · theorem"]:::target
    N30["extension-unique · lemma"]
    N31["rational-subsequence · theorem"]:::target
    N32["grid-iff-prefix · lemma"]
    N33["round-error · theorem"]:::target
    N34["round-mean · lemma"]
    N35["moving-window · lemma"]
    N36["test-round · lemma"]
    N37["extract · lemma"]
    N38["line-independent · lemma"]
    N39["mirror · lemma"]
    N40["test-error · lemma"]
    N41["line-continuous · theorem"]:::target
    N42["line-transfer · theorem"]:::target
    N43["limit-lipschitz · theorem"]:::target
    N44["compact-both-models · theorem"]:::target
    N45["tends-extends · lemma"]
    N46["line-lipschitz · theorem"]:::target
    N47["upgrade · lemma"]
    N48["extension-exists · lemma"]
    N49["extend-grid · theorem"]:::target
    N50["extract-lines · theorem"]:::target
    N51["criterion · theorem"]:::target
    N52["universal-lines · theorem"]:::target
    N53["compact-test · theorem"]:::target
    N54["full-criterion · theorem"]:::target
    N55["asymptotic-equicontinuity · theorem"]:::target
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
    N0 -.-> N26
    N2 --> N26
    N0 -.-> N27
    N10 --> N27
    N12 --> N27
    N0 -.-> N28
    N4 --> N28
    N3 --> N28
    N15 --> N28
    N0 -.-> N29
    N17 --> N29
    N16 --> N29
    N0 -.-> N30
    N20 --> N30
    N0 -.-> N31
    N25 --> N31
    N8 --> N31
    N10 --> N31
    N0 -.-> N32
    N14 --> N32
    N25 --> N32
    N13 --> N32
    N0 -.-> N33
    N28 --> N33
    N0 -.-> N34
    N6 --> N34
    N28 --> N34
    N2 --> N34
    N0 -.-> N35
    N5 --> N35
    N33 --> N35
    N0 -.-> N36
    N18 --> N36
    N22 --> N36
    N28 --> N36
    N34 --> N36
    N2 --> N36
    N0 -.-> N37
    N26 --> N37
    N35 --> N37
    N11 --> N37
    N0 -.-> N38
    N25 --> N38
    N35 --> N38
    N28 --> N38
    N0 -.-> N39
    N7 --> N39
    N9 --> N39
    N26 --> N39
    N35 --> N39
    N1 --> N39
    N0 -.-> N40
    N35 --> N40
    N19 --> N40
    N5 --> N40
    N36 --> N40
    N21 --> N40
    N0 -.-> N41
    N23 --> N41
    N38 --> N41
    N10 --> N41
    N0 -.-> N42
    N27 --> N42
    N25 --> N42
    N39 --> N42
    N0 -.-> N43
    N29 --> N43
    N40 --> N43
    N35 --> N43
    N28 --> N43
    N0 -.-> N44
    N41 --> N44
    N38 --> N44
    N28 --> N44
    N5 --> N44
    N10 --> N44
    N24 --> N44
    N0 -.-> N45
    N25 --> N45
    N43 --> N45
    N0 -.-> N46
    N25 --> N46
    N43 --> N46
    N0 -.-> N47
    N44 --> N47
    N41 --> N47
    N42 --> N47
    N0 -.-> N48
    N30 --> N48
    N37 --> N48
    N25 --> N48
    N45 --> N48
    N0 -.-> N49
    N48 --> N49
    N30 --> N49
    N37 --> N49
    N45 --> N49
    N0 -.-> N50
    N49 --> N50
    N31 --> N50
    N47 --> N50
    N0 -.-> N51
    N49 --> N51
    N32 --> N51
    N38 --> N51
    N47 --> N51
    N0 -.-> N52
    N50 --> N52
    N0 -.-> N53
    N50 --> N53
    N10 --> N53
    N0 -.-> N54
    N51 --> N54
    N0 -.-> N55
    N53 --> N55
    classDef target stroke-width:3px
```

## Lean 任务

- `grid` ← 无待完成的上游任务
- `windows` ← 无待完成的上游任务
- `rounding` ← 无待完成的上游任务
- `inverse` ← 无待完成的上游任务
- `moving` ← rounding
- `compare` ← rounding
- `extract` ← windows, rounding, moving
- `mirror` ← windows, rounding, moving
- `test` ← rounding, inverse, moving, compare
- `lift` ← grid, windows, rounding, moving, mirror
- `bound` ← rounding, inverse, moving, compare, test
- `unique` ← grid, rounding, inverse, moving, compare, test, bound
- `canonical` ← grid, rounding, inverse, moving, compare, test, bound
- `extend` ← grid, windows, rounding, inverse, moving, compare, test, bound, unique, extract
- `continuous` ← grid, rounding, moving, canonical
- `uniform` ← grid, rounding, moving, canonical, continuous
- `combine` ← grid, windows, rounding, inverse, moving, compare, test, bound, unique, extract, extend, canonical, mirror, lift, continuous, uniform
- `criterion` ← grid, windows, rounding, inverse, moving, compare, test, bound, unique, extract, extend, canonical, mirror, lift, continuous, uniform, combine
- `near` ← grid, windows, rounding, inverse, moving, compare, test, bound, unique, extract, extend, canonical, mirror, lift, continuous, uniform, combine
