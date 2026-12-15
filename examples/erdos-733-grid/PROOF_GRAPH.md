# 证明依赖图

Erdős #733 · 四方向网格迫使任意实现含有大量例外点

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["finite-both · reference"]
    N3["graph-fiber · reference"]
    N4["cover · reference"]
    N5["compare-counts · reference"]
    N6["bad-set · reference"]
    N7["sparse-limit · reference"]
    N8["disjoint-pairs · lemma"]
    N9["excess-card · lemma"]
    N10["incidence-swap · lemma"]
    N11["mass-eq · lemma"]
    N12["grid-inj · lemma"]
    N13["different · lemma"]
    N14["threshold-bounds · lemma"]
    N15["tenth · lemma"]
    N16["sqrt-sandwich · lemma"]
    N17["log-sum · lemma"]
    N18["change-base · lemma"]
    N19["project · lemma"]
    N20["decompose · theorem"]:::target
    N21["second-moment · theorem"]:::target
    N22["family-weight · lemma"]
    N23["positive-terms · lemma"]
    N24["test-family · lemma"]
    N25["board-card · theorem"]:::target
    N26["threshold-scale · lemma"]
    N27["row-family · lemma"]
    N28["column-family · lemma"]
    N29["plus-family · lemma"]
    N30["minus-family · lemma"]
    N31["approx · lemma"]
    N32["first-moment · theorem"]:::target
    N33["place · lemma"]
    N34["ninth · theorem"]:::target
    N35["four-covers · theorem"]:::target
    N36["restricted-incidence · theorem"]:::target
    N37["grid-mass · theorem"]:::target
    N38["mass-upper · theorem"]:::target
    N39["obstruction · theorem"]:::target
    N40["missing · lemma"]
    N41["strict-count · theorem"]:::target
    N42["force-many · theorem"]:::target
    N43["strict-tenth · theorem"]:::target
    N44["uniform-deficit · theorem"]:::target
    N45["strict-eventually · lemma"]
    N46["no-cover · theorem"]:::target
    N47["difference-zero · theorem"]:::target
    N48["limit-iff · theorem"]:::target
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
    N3 --> N19
    N0 -.-> N20
    N5 --> N20
    N4 --> N20
    N0 -.-> N21
    N8 --> N21
    N9 --> N21
    N0 -.-> N22
    N10 --> N22
    N0 -.-> N23
    N11 --> N23
    N0 -.-> N24
    N11 --> N24
    N0 -.-> N25
    N12 --> N25
    N0 -.-> N26
    N16 --> N26
    N0 -.-> N27
    N19 --> N27
    N0 -.-> N28
    N19 --> N28
    N0 -.-> N29
    N19 --> N29
    N0 -.-> N30
    N19 --> N30
    N0 -.-> N31
    N5 --> N31
    N20 --> N31
    N17 --> N31
    N0 -.-> N32
    N21 --> N32
    N0 -.-> N33
    N25 --> N33
    N0 -.-> N34
    N26 --> N34
    N0 -.-> N35
    N28 --> N35
    N13 --> N35
    N22 --> N35
    N30 --> N35
    N29 --> N35
    N27 --> N35
    N0 -.-> N36
    N32 --> N36
    N10 --> N36
    N0 -.-> N37
    N35 --> N37
    N24 --> N37
    N0 -.-> N38
    N23 --> N38
    N36 --> N38
    N0 -.-> N39
    N1 --> N39
    N37 --> N39
    N38 --> N39
    N33 --> N39
    N0 -.-> N40
    N38 --> N40
    N39 --> N40
    N14 --> N40
    N0 -.-> N41
    N4 --> N41
    N2 --> N41
    N40 --> N41
    N0 -.-> N42
    N6 --> N42
    N40 --> N42
    N0 -.-> N43
    N41 --> N43
    N15 --> N43
    N0 -.-> N44
    N34 --> N44
    N41 --> N44
    N0 -.-> N45
    N44 --> N45
    N0 -.-> N46
    N5 --> N46
    N45 --> N46
    N0 -.-> N47
    N31 --> N47
    N18 --> N47
    N7 --> N47
    N45 --> N47
    N0 -.-> N48
    N47 --> N48
    classDef target stroke-width:3px
```

## Lean 任务

- `pairs` ← 无待完成的上游任务
- `mass` ← 无待完成的上游任务
- `grid` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `counts` ← 无待完成的上游任务
- `moment` ← pairs
- `comparison` ← counts
- `inc` ← pairs, moment
- `test` ← pairs, moment, inc, mass
- `family` ← inc
- `axes` ← family
- `diagonals` ← family
- `four` ← inc, family, axes, diagonals
- `test-grid` ← inc, mass, family, axes, diagonals, four
- `witness` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid
- `threshold` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid, witness
- `strict` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid, witness, threshold
- `tenth` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid, witness, threshold, strict
- `deficit` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid, witness, threshold, strict, scale
- `transfer` ← pairs, moment, inc, mass, test, grid, family, axes, diagonals, four, test-grid, witness, threshold, strict, scale, deficit, counts, comparison
