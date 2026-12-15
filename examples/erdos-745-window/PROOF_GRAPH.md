# 证明依赖图

Erdős #745 · 两种随机图模型的统一临界窗

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["edge-cylinder · reference"]
    N2["lym · reference"]
    N3["height · reference"]
    N4["short · reference"]
    N5["balance · reference"]
    N6["critical-mean · reference"]
    N7["critical-pair · reference"]
    N8["coordinates · lemma"]
    N9["critical-moment · lemma"]
    N10["scale · lemma"]
    N11["branch · lemma"]
    N12["density-ratio · lemma"]
    N13["second-moment · lemma"]
    N14["volume-mono · lemma"]
    N15["volume · lemma"]
    N16["pigeonhole · lemma"]
    N17["encode · lemma"]
    N18["reach · lemma"]
    N19["indicators · lemma"]
    N20["pairs · lemma"]
    N21["atoms · lemma"]
    N22["outside · lemma"]
    N23["finite-events · lemma"]
    N24["monotone · lemma"]
    N25["critical-variance · theorem"]:::target
    N26["shift-path · lemma"]
    N27["rank · lemma"]
    N28["moments · lemma"]
    N29["factorial · lemma"]
    N30["binomial · theorem"]:::target
    N31["count · lemma"]
    N32["concentration · theorem"]:::target
    N33["split · lemma"]
    N34["distribution · theorem"]:::target
    N35["near-tail · lemma"]
    N36["conditional · theorem"]:::target
    N37["restricted · lemma"]
    N38["drift · lemma"]
    N39["center · lemma"]
    N40["mixture · theorem"]:::target
    N41["sum-bound · lemma"]
    N42["root · lemma"]
    N43["exponent · lemma"]
    N44["likely · lemma"]
    N45["transport · theorem"]:::target
    N46["rare · lemma"]
    N47["comparison · lemma"]
    N48["big · lemma"]
    N49["gain · lemma"]
    N50["existence · theorem"]:::target
    N51["sandwich · lemma"]
    N52["many · lemma"]
    N53["bounded · lemma"]
    N54["window-bound · lemma"]
    N55["fixed-window · theorem"]:::target
    N56["sequence · theorem"]:::target
    N57["independent-window · theorem"]:::target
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
    N1 --> N19
    N0 -.-> N20
    N7 --> N20
    N0 -.-> N21
    N8 --> N21
    N0 -.-> N22
    N8 --> N22
    N0 -.-> N23
    N8 --> N23
    N0 -.-> N24
    N2 --> N24
    N8 --> N24
    N0 -.-> N25
    N9 --> N25
    N0 -.-> N26
    N11 --> N26
    N10 --> N26
    N0 -.-> N27
    N18 --> N27
    N0 -.-> N28
    N19 --> N28
    N8 --> N28
    N0 -.-> N29
    N20 --> N29
    N0 -.-> N30
    N21 --> N30
    N0 -.-> N31
    N17 --> N31
    N27 --> N31
    N0 -.-> N32
    N28 --> N32
    N0 -.-> N33
    N30 --> N33
    N0 -.-> N34
    N31 --> N34
    N0 -.-> N35
    N10 --> N35
    N32 --> N35
    N0 -.-> N36
    N33 --> N36
    N0 -.-> N37
    N33 --> N37
    N0 -.-> N38
    N35 --> N38
    N0 -.-> N39
    N35 --> N39
    N0 -.-> N40
    N37 --> N40
    N8 --> N40
    N0 -.-> N41
    N37 --> N41
    N0 -.-> N42
    N26 --> N42
    N3 --> N42
    N4 --> N42
    N38 --> N42
    N0 -.-> N43
    N12 --> N43
    N38 --> N43
    N0 -.-> N44
    N15 --> N44
    N29 --> N44
    N13 --> N44
    N38 --> N44
    N0 -.-> N45
    N41 --> N45
    N22 --> N45
    N32 --> N45
    N0 -.-> N46
    N37 --> N46
    N41 --> N46
    N0 -.-> N47
    N23 --> N47
    N41 --> N47
    N24 --> N47
    N8 --> N47
    N0 -.-> N48
    N42 --> N48
    N5 --> N48
    N0 -.-> N49
    N43 --> N49
    N6 --> N49
    N0 -.-> N50
    N46 --> N50
    N0 -.-> N51
    N47 --> N51
    N38 --> N51
    N0 -.-> N52
    N44 --> N52
    N49 --> N52
    N51 --> N52
    N14 --> N52
    N0 -.-> N53
    N48 --> N53
    N51 --> N53
    N14 --> N53
    N23 --> N53
    N0 -.-> N54
    N52 --> N54
    N53 --> N54
    N16 --> N54
    N23 --> N54
    N0 -.-> N55
    N54 --> N55
    N0 -.-> N56
    N55 --> N56
    N34 --> N56
    N0 -.-> N57
    N39 --> N57
    N55 --> N57
    N41 --> N57
    N35 --> N57
    N22 --> N57
    N23 --> N57
    classDef target stroke-width:3px
```

## Lean 任务

- `coordinates` ← 无待完成的上游任务
- `indicators` ← 无待完成的上游任务
- `critical-moment` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `branch` ← 无待完成的上游任务
- `density-ratio` ← 无待完成的上游任务
- `pairs` ← 无待完成的上游任务
- `second-moment` ← 无待完成的上游任务
- `volume-mono` ← 无待完成的上游任务
- `volume` ← 无待完成的上游任务
- `pigeonhole` ← 无待完成的上游任务
- `encode` ← 无待完成的上游任务
- `reach` ← 无待完成的上游任务
- `atoms` ← coordinates
- `finite-events` ← coordinates
- `moments` ← coordinates, indicators
- `shift-path` ← scale, branch
- `factorial` ← pairs
- `rank` ← reach
- `split` ← coordinates, atoms
- `near-tail` ← coordinates, indicators, moments, scale
- `count` ← encode, reach, rank
- `restricted` ← coordinates, atoms, split
- `sum-bound` ← coordinates, atoms, split, restricted, indicators, moments
- `rare` ← coordinates, atoms, split, restricted, sum-bound
- `monotone` ← coordinates, atoms, split, restricted, sum-bound, finite-events
- `drift` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail
- `root` ← coordinates, indicators, moments, scale, near-tail, drift, branch, shift-path
- `exponent` ← coordinates, indicators, moments, scale, near-tail, drift, density-ratio
- `likely` ← coordinates, indicators, moments, scale, near-tail, drift, pairs, factorial, second-moment, volume
- `big` ← coordinates, indicators, moments, scale, near-tail, drift, branch, shift-path, root
- `gain` ← coordinates, indicators, moments, scale, near-tail, drift, density-ratio, exponent
- `bounded` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, branch, shift-path, root, big, volume-mono
- `many` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, density-ratio, exponent, pairs, factorial, second-moment, volume-mono, volume, gain, likely
- `window-bound` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, branch, shift-path, root, big, density-ratio, exponent, pairs, factorial, second-moment, volume-mono, volume, pigeonhole, gain, likely, many, bounded
- `fixed-window` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, branch, shift-path, root, big, density-ratio, exponent, pairs, factorial, second-moment, volume-mono, volume, pigeonhole, gain, likely, many, bounded, window-bound
- `sequence` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, branch, shift-path, root, big, density-ratio, exponent, pairs, factorial, second-moment, volume-mono, volume, pigeonhole, gain, likely, many, bounded, window-bound, fixed-window, encode, reach, rank, count
- `center` ← coordinates, atoms, split, restricted, indicators, moments, sum-bound, finite-events, monotone, scale, near-tail, drift, branch, shift-path, root, big, density-ratio, exponent, pairs, factorial, second-moment, volume-mono, volume, pigeonhole, gain, likely, many, bounded, window-bound, fixed-window
