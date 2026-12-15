# 证明依赖图

Erdős #745 · 临界图两模型的整列分布比较

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["size-coordinates · reference"]
    N2["capacity · reference"]
    N3["card-graphs · reference"]
    N4["atom · reference"]
    N5["mean · reference"]
    N6["var-edges · reference"]
    N7["transfer · reference"]
    N8["rs-pos · reference"]
    N9["rs-sq · reference"]
    N10["rs-cube · reference"]
    N11["rs-tendsto · reference"]
    N12["near-avg · reference"]
    N13["threshold · reference"]
    N14["path-apply · reference"]
    N15["measurable-path · reference"]
    N16["law-prob · reference"]
    N17["layer-prob · reference"]
    N18["coord-continuous · reference"]
    N19["separable · reference"]
    N20["subsequence · reference"]
    N21["sequence-map · reference"]
    N22["shared-subsequence · reference"]
    N23["mem-cluster · lemma"]
    N24["closed-reach · lemma"]
    N25["flag-gap · lemma"]
    N26["square-gain · lemma"]
    N27["endpoints-mk · lemma"]
    N28["compress-delta · lemma"]
    N29["in-pool · lemma"]
    N30["half-parameter · lemma"]
    N31["canonical-window · lemma"]
    N32["remaining-edges · lemma"]
    N33["root-error · lemma"]
    N34["absolute-deviation · lemma"]
    N35["hilbert-pair · lemma"]
    N36["eventual-pair · lemma"]
    N37["entry-le · lemma"]
    N38["merged · lemma"]
    N39["outside-unchanged · lemma"]
    N40["mass-sum · lemma"]
    N41["before-sum · lemma"]
    N42["graph-fiber · lemma"]
    N43["windows · lemma"]
    N44["expectation-abs · lemma"]
    N45["signal-injective · lemma"]
    N46["root-pos · lemma"]
    N47["pool-pos · lemma"]
    N48["fixed-integral · lemma"]
    N49["expectation-layer · lemma"]
    N50["parameter-match · lemma"]
    N51["observe-cont · lemma"]
    N52["same-order · lemma"]
    N53["match-by-tests · lemma"]
    N54["root-sum · lemma"]
    N55["test-limit · lemma"]
    N56["total-join · theorem"]:::target
    N57["sum-roots · lemma"]
    N58["count-roots · lemma"]
    N59["padded-sum · lemma"]
    N60["count-join · lemma"]
    N61["norm-total · theorem"]:::target
    N62["zero-rank · lemma"]
    N63["growing · lemma"]
    N64["total-nonneg · lemma"]
    N65["rank-squared · theorem"]:::target
    N66["energy-step · lemma"]
    N67["signal-step · theorem"]:::target
    N68["sample-dist · lemma"]
    N69["expectation-step · lemma"]
    N70["telescope · lemma"]
    N71["layer-limit · theorem"]:::target
    N72["mean-bound · lemma"]
    N73["graph-expectation · lemma"]
    N74["integral-bound · theorem"]:::target
    N75["integral-limit · theorem"]:::target
    N76["compare-models · lemma"]
    N77["joint-limits · theorem"]:::target
    N78["joint-subsequence · theorem"]:::target
    N79["metric-limit · theorem"]:::target
    N80["all-integrals · theorem"]:::target
    N81["metric-actual · theorem"]:::target
    N82["subsequence-equivalence · theorem"]:::target
    N83["critical-distance · theorem"]:::target
    N84["universal-pair · theorem"]:::target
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
    N8 --> N31
    N0 -.-> N32
    N10 --> N32
    N9 --> N32
    N0 -.-> N33
    N10 --> N33
    N8 --> N33
    N9 --> N33
    N11 --> N33
    N0 -.-> N34
    N5 --> N34
    N12 --> N34
    N6 --> N34
    N0 -.-> N35
    N16 --> N35
    N17 --> N35
    N0 -.-> N36
    N16 --> N36
    N17 --> N36
    N0 -.-> N37
    N18 --> N37
    N0 -.-> N38
    N24 --> N38
    N23 --> N38
    N0 -.-> N39
    N24 --> N39
    N23 --> N39
    N0 -.-> N40
    N27 --> N40
    N0 -.-> N41
    N29 --> N41
    N0 -.-> N42
    N29 --> N42
    N1 --> N42
    N3 --> N42
    N0 -.-> N43
    N32 --> N43
    N33 --> N43
    N8 --> N43
    N0 -.-> N44
    N34 --> N44
    N0 -.-> N45
    N37 --> N45
    N0 -.-> N46
    N23 --> N46
    N38 --> N46
    N0 -.-> N47
    N41 --> N47
    N0 -.-> N48
    N42 --> N48
    N15 --> N48
    N0 -.-> N49
    N4 --> N49
    N2 --> N49
    N3 --> N49
    N42 --> N49
    N0 -.-> N50
    N12 --> N50
    N10 --> N50
    N9 --> N50
    N33 --> N50
    N43 --> N50
    N0 -.-> N51
    N37 --> N51
    N19 --> N51
    N45 --> N51
    N0 -.-> N52
    N23 --> N52
    N46 --> N52
    N39 --> N52
    N0 -.-> N53
    N51 --> N53
    N0 -.-> N54
    N23 --> N54
    N52 --> N54
    N46 --> N54
    N39 --> N54
    N0 -.-> N55
    N51 --> N55
    N53 --> N55
    N0 -.-> N56
    N54 --> N56
    N0 -.-> N57
    N23 --> N57
    N54 --> N57
    N0 -.-> N58
    N46 --> N58
    N57 --> N58
    N0 -.-> N59
    N57 --> N59
    N0 -.-> N60
    N58 --> N60
    N54 --> N60
    N46 --> N60
    N52 --> N60
    N13 --> N60
    N0 -.-> N61
    N14 --> N61
    N59 --> N61
    N0 -.-> N62
    N59 --> N62
    N14 --> N62
    N0 -.-> N63
    N60 --> N63
    N25 --> N63
    N13 --> N63
    N0 -.-> N64
    N62 --> N64
    N61 --> N64
    N0 -.-> N65
    N63 --> N65
    N60 --> N65
    N26 --> N65
    N0 -.-> N66
    N60 --> N66
    N65 --> N66
    N52 --> N66
    N56 --> N66
    N0 -.-> N67
    N28 --> N67
    N64 --> N67
    N66 --> N67
    N0 -.-> N68
    N27 --> N68
    N67 --> N68
    N64 --> N68
    N40 --> N68
    N0 -.-> N69
    N68 --> N69
    N47 --> N69
    N32 --> N69
    N0 -.-> N70
    N69 --> N70
    N0 -.-> N71
    N70 --> N71
    N0 -.-> N72
    N70 --> N72
    N0 -.-> N73
    N72 --> N73
    N44 --> N73
    N49 --> N73
    N0 -.-> N74
    N48 --> N74
    N73 --> N74
    N37 --> N74
    N0 -.-> N75
    N74 --> N75
    N33 --> N75
    N0 -.-> N76
    N75 --> N76
    N0 -.-> N77
    N76 --> N77
    N35 --> N77
    N55 --> N77
    N19 --> N77
    N21 --> N77
    N7 --> N77
    N0 -.-> N78
    N76 --> N78
    N77 --> N78
    N20 --> N78
    N0 -.-> N79
    N78 --> N79
    N19 --> N79
    N0 -.-> N80
    N78 --> N80
    N0 -.-> N81
    N36 --> N81
    N79 --> N81
    N50 --> N81
    N0 -.-> N82
    N80 --> N82
    N0 -.-> N83
    N30 --> N83
    N81 --> N83
    N0 -.-> N84
    N31 --> N84
    N16 --> N84
    N50 --> N84
    N21 --> N84
    N22 --> N84
    N82 --> N84
    classDef target stroke-width:3px
```

## Lean 任务

- `connected` ← 无待完成的上游任务
- `encoding` ← 无待完成的上游任务
- `coordinates` ← 无待完成的上游任务
- `pair-count` ← 无待完成的上游任务
- `capacity-bound` ← 无待完成的上游任务
- `noise` ← 无待完成的上游任务
- `window` ← 无待完成的上游任务
- `merge` ← connected
- `observe` ← encoding
- `fiber` ← pair-count
- `parameters` ← capacity-bound, window
- `inside` ← connected, merge
- `test` ← encoding, observe
- `integrals` ← pair-count, fiber
- `condition` ← pair-count, fiber
- `roots` ← connected, merge, inside
- `squares` ← connected, merge, inside, roots
- `counts` ← connected, merge, inside, roots, squares
- `sorted` ← connected, merge, inside, roots, squares
- `crossing` ← connected, merge, inside, roots, squares, counts
- `normalized` ← connected, merge, inside, roots, squares, sorted
- `movement` ← connected, merge, inside, roots, squares, counts, crossing
- `energy` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized
- `response` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, energy
- `drift` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, energy, coordinates, response
- `adjacent` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, energy, coordinates, response, drift, pair-count, capacity-bound
- `layers` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound
- `large` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers
- `estimate` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise
- `limit` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window
- `partners` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit
- `identify` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners
- `metric` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners, identify
- `equiv` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners, identify, metric
- `actual` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners, identify, metric, parameters
- `common` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners, identify, metric, equiv, parameters
- `center` ← connected, merge, inside, roots, squares, counts, crossing, movement, sorted, normalized, encoding, energy, coordinates, response, drift, pair-count, adjacent, capacity-bound, layers, fiber, integrals, condition, large, noise, estimate, window, limit, observe, test, partners, identify, metric, parameters, actual
