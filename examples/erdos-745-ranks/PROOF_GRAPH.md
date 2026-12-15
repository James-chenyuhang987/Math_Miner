# 证明依赖图

Erdős #745 · 临界随机图所有分量排名的同时估计

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["card-graphs · reference"]
    N2["on-bound · reference"]
    N3["outside-eq · reference"]
    N4["u-mono · reference"]
    N5["u-not · reference"]
    N6["u-inter · reference"]
    N7["rs-pos · reference"]
    N8["rs-sq · reference"]
    N9["rs-cube · reference"]
    N10["rs-tendsto · reference"]
    N11["near-concentration · reference"]
    N12["sandwich · reference"]
    N13["shift-root · reference"]
    N14["volume-expectation · reference"]
    N15["shift-big · reference"]
    N16["root-mono · reference"]
    N17["volume-mono · reference"]
    N18["gain-window · reference"]
    N19["volume-likely · reference"]
    N20["enough-volume · reference"]
    N21["decode-size · reference"]
    N22["decode-bijective · reference"]
    N23["count-eq · reference"]
    N24["near-band · reference"]
    N25["filter-threshold · lemma"]
    N26["volume-sum · lemma"]
    N27["edge-budget · lemma"]
    N28["mem-group · lemma"]
    N29["choose-all · lemma"]
    N30["rs-one · lemma"]
    N31["mass-eq · lemma"]
    N32["eight-root · lemma"]
    N33["room · lemma"]
    N34["threshold · theorem"]:::target
    N35["volume-lower · lemma"]
    N36["count-budget · theorem"]:::target
    N37["group-local · lemma"]
    N38["path-balance · lemma"]
    N39["rescale · lemma"]
    N40["dense-prob · lemma"]
    N41["total-failure · lemma"]
    N42["antitone-rank · theorem"]:::target
    N43["rank-bound · lemma"]
    N44["volume-to-rank · lemma"]
    N45["order-min · lemma"]
    N46["outside-local · lemma"]
    N47["volume-tail · lemma"]
    N48["dense-all · lemma"]
    N49["joint-count · lemma"]
    N50["short-scale · lemma"]
    N51["disjoint-root-bound · lemma"]
    N52["finite-rank · lemma"]
    N53["joint-distribution · theorem"]:::target
    N54["hit-volume · lemma"]
    N55["fixed-ranks · theorem"]:::target
    N56["row-window · lemma"]
    N57["independent-ranks · theorem"]:::target
    N58["chunk-cross · lemma"]
    N59["chunk-deviation · lemma"]
    N60["volume-down · lemma"]
    N61["truncated-second · lemma"]
    N62["ladder-scale · lemma"]
    N63["deviation-tail · lemma"]
    N64["all-rungs · lemma"]
    N65["sparse-all · lemma"]
    N66["profile-bound · lemma"]
    N67["fixed-profile · theorem"]:::target
    N68["fixed-simultaneous · theorem"]:::target
    N69["independent-profile · theorem"]:::target
    N70["independent-simultaneous · theorem"]:::target
    N71["pair-sequence · theorem"]:::target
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
    N9 --> N30
    N7 --> N30
    N8 --> N30
    N0 -.-> N31
    N9 --> N31
    N7 --> N31
    N8 --> N31
    N0 -.-> N32
    N9 --> N32
    N0 -.-> N33
    N10 --> N33
    N24 --> N33
    N11 --> N33
    N2 --> N33
    N3 --> N33
    N7 --> N33
    N5 --> N33
    N0 -.-> N34
    N25 --> N34
    N0 -.-> N35
    N26 --> N35
    N0 -.-> N36
    N27 --> N36
    N0 -.-> N37
    N28 --> N37
    N0 -.-> N38
    N30 --> N38
    N7 --> N38
    N13 --> N38
    N31 --> N38
    N14 --> N38
    N0 -.-> N39
    N31 --> N39
    N30 --> N39
    N7 --> N39
    N8 --> N39
    N20 --> N39
    N0 -.-> N40
    N18 --> N40
    N31 --> N40
    N30 --> N40
    N7 --> N40
    N8 --> N40
    N19 --> N40
    N0 -.-> N41
    N32 --> N41
    N0 -.-> N42
    N34 --> N42
    N0 -.-> N43
    N34 --> N43
    N23 --> N43
    N0 -.-> N44
    N34 --> N44
    N35 --> N44
    N0 -.-> N45
    N36 --> N45
    N34 --> N45
    N35 --> N45
    N0 -.-> N46
    N37 --> N46
    N0 -.-> N47
    N12 --> N47
    N30 --> N47
    N4 --> N47
    N5 --> N47
    N38 --> N47
    N17 --> N47
    N0 -.-> N48
    N40 --> N48
    N12 --> N48
    N41 --> N48
    N17 --> N48
    N0 -.-> N49
    N22 --> N49
    N21 --> N49
    N43 --> N49
    N0 -.-> N50
    N30 --> N50
    N45 --> N50
    N43 --> N50
    N31 --> N50
    N1 --> N50
    N0 -.-> N51
    N46 --> N51
    N37 --> N51
    N16 --> N51
    N0 -.-> N52
    N31 --> N52
    N30 --> N52
    N6 --> N52
    N4 --> N52
    N39 --> N52
    N47 --> N52
    N44 --> N52
    N0 -.-> N53
    N49 --> N53
    N0 -.-> N54
    N51 --> N54
    N14 --> N54
    N0 -.-> N55
    N50 --> N55
    N52 --> N55
    N45 --> N55
    N7 --> N55
    N10 --> N55
    N30 --> N55
    N31 --> N55
    N4 --> N55
    N0 -.-> N56
    N28 --> N56
    N54 --> N56
    N0 -.-> N57
    N55 --> N57
    N33 --> N57
    N7 --> N57
    N10 --> N57
    N0 -.-> N58
    N56 --> N58
    N0 -.-> N59
    N58 --> N59
    N0 -.-> N60
    N58 --> N60
    N31 --> N60
    N38 --> N60
    N0 -.-> N61
    N59 --> N61
    N60 --> N61
    N0 -.-> N62
    N32 --> N62
    N8 --> N62
    N60 --> N62
    N31 --> N62
    N43 --> N62
    N30 --> N62
    N50 --> N62
    N44 --> N62
    N0 -.-> N63
    N60 --> N63
    N7 --> N63
    N61 --> N63
    N0 -.-> N64
    N62 --> N64
    N31 --> N64
    N0 -.-> N65
    N63 --> N65
    N12 --> N65
    N15 --> N65
    N41 --> N65
    N5 --> N65
    N17 --> N65
    N0 -.-> N66
    N64 --> N66
    N48 --> N66
    N65 --> N66
    N6 --> N66
    N4 --> N66
    N0 -.-> N67
    N29 --> N67
    N66 --> N67
    N7 --> N67
    N10 --> N67
    N0 -.-> N68
    N67 --> N68
    N45 --> N68
    N0 -.-> N69
    N67 --> N69
    N7 --> N69
    N10 --> N69
    N33 --> N69
    N0 -.-> N70
    N68 --> N70
    N33 --> N70
    N7 --> N70
    N10 --> N70
    N4 --> N70
    N0 -.-> N71
    N68 --> N71
    N53 --> N71
    classDef target stroke-width:3px
```

## Lean 任务

- `rank` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `transfer` ← 无待完成的上游任务
- `local` ← 无待完成的上游任务
- `series` ← 无待完成的上游任务
- `choices` ← 无待完成的上游任务
- `volume` ← rank
- `joint-pair` ← rank
- `means` ← scale
- `gain` ← scale
- `restriction` ← local
- `gain-all` ← scale, series
- `edges` ← rank, volume
- `markov` ← scale, means
- `outside` ← local, restriction
- `small` ← rank, volume, scale, edges
- `finite` ← rank, volume, scale, means, markov, gain
- `row` ← local, restriction, outside
- `each` ← rank, volume, scale, edges, means, markov, gain, finite, small
- `row-window` ← local, restriction, outside, row
- `independent` ← rank, volume, scale, edges, means, markov, gain, finite, small, each, transfer
- `moment` ← local, restriction, outside, row, row-window
- `trunc` ← scale, means, local, restriction, outside, row, row-window, moment
- `deviation` ← scale, means, local, restriction, outside, row, row-window, moment, trunc
- `ladder` ← rank, volume, scale, edges, means, small, local, restriction, outside, row, row-window, moment, trunc, series
- `tail-all` ← scale, means, local, restriction, outside, row, row-window, moment, trunc, deviation, series
- `profile` ← rank, volume, scale, edges, means, small, local, restriction, outside, row, row-window, moment, trunc, deviation, series, gain-all, tail-all, choices, ladder
- `joint` ← rank, volume, scale, edges, means, small, local, restriction, outside, row, row-window, moment, trunc, deviation, series, gain-all, tail-all, choices, ladder, profile
- `joint-free` ← rank, volume, scale, edges, means, small, transfer, local, restriction, outside, row, row-window, moment, trunc, deviation, series, gain-all, tail-all, choices, ladder, profile, joint
- `sequence` ← rank, volume, scale, edges, means, small, local, restriction, outside, row, row-window, moment, trunc, deviation, series, gain-all, tail-all, choices, ladder, profile, joint, joint-pair
