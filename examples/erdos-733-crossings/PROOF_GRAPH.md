# 证明依赖图

Erdős #733 · 每个配置点至多属于两条大直线的构造与计数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["all-rich-lines · reference"]
    N2["meet-finite · reference"]
    N3["recover · reference"]
    N4["finite-both · reference"]
    N5["core-inj · reference"]
    N6["add-ray · reference"]
    N7["core-bound · reference"]
    N8["subset-full · reference"]
    N9["pencil-count · reference"]
    N10["separating · lemma"]
    N11["graph-fiber · lemma"]
    N12["hits · lemma"]
    N13["preserve · lemma"]
    N14["pick-crossings · lemma"]
    N15["meet-one · lemma"]
    N16["disjoint-counts · lemma"]
    N17["empty · lemma"]
    N18["strip-height · lemma"]
    N19["strip-sum · lemma"]
    N20["strip-card · lemma"]
    N21["range-zero · lemma"]
    N22["small-step · lemma"]
    N23["zero-strip · lemma"]
    N24["strip-bound · lemma"]
    N25["subset-lists · lemma"]
    N26["incidence · theorem"]:::target
    N27["transverse · theorem"]:::target
    N28["step-bill · lemma"]
    N29["big-step · lemma"]
    N30["incidence-core · theorem"]:::target
    N31["insert-line · theorem"]:::target
    N32["list-partition · theorem"]:::target
    N33["isolated · lemma"]
    N34["pad · lemma"]
    N35["build-lines · theorem"]:::target
    N36["list-of-simple · lemma"]
    N37["realize-pair · theorem"]:::target
    N38["sandwich · theorem"]:::target
    N39["triangle · theorem"]:::target
    N40["pair-count · theorem"]:::target
    N41["upper · theorem"]:::target
    N42["strict-pencil · theorem"]:::target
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
    N1 --> N27
    N11 --> N27
    N12 --> N27
    N2 --> N27
    N10 --> N27
    N0 -.-> N28
    N20 --> N28
    N19 --> N28
    N0 -.-> N29
    N21 --> N29
    N18 --> N29
    N0 -.-> N30
    N26 --> N30
    N0 -.-> N31
    N6 --> N31
    N16 --> N31
    N15 --> N31
    N14 --> N31
    N13 --> N31
    N27 --> N31
    N0 -.-> N32
    N30 --> N32
    N0 -.-> N33
    N31 --> N33
    N0 -.-> N34
    N31 --> N34
    N0 -.-> N35
    N29 --> N35
    N17 --> N35
    N31 --> N35
    N33 --> N35
    N22 --> N35
    N28 --> N35
    N24 --> N35
    N20 --> N35
    N18 --> N35
    N23 --> N35
    N0 -.-> N36
    N1 --> N36
    N34 --> N36
    N3 --> N36
    N0 -.-> N37
    N35 --> N37
    N36 --> N37
    N0 -.-> N38
    N17 --> N38
    N4 --> N38
    N36 --> N38
    N25 --> N38
    N0 -.-> N39
    N7 --> N39
    N37 --> N39
    N0 -.-> N40
    N37 --> N40
    N38 --> N40
    N0 -.-> N41
    N5 --> N41
    N32 --> N41
    N38 --> N41
    N25 --> N41
    N0 -.-> N42
    N4 --> N42
    N9 --> N42
    N8 --> N42
    N25 --> N42
    N39 --> N42
    classDef target stroke-width:3px
```

## Lean 任务

- `projection` ← 无待完成的上游任务
- `preserve` ← 无待完成的上游任务
- `locations` ← 无待完成的上游任务
- `strip` ← 无待完成的上游任务
- `budget` ← 无待完成的上游任务
- `transverse` ← projection
- `shift` ← strip
- `cost` ← strip
- `append` ← projection, transverse, preserve, locations
- `extension` ← projection, transverse, preserve, locations, append
- `configuration` ← projection, transverse, preserve, locations, append, extension, strip, shift, cost
- `lists` ← projection, transverse, preserve, locations, append, extension, strip, shift, cost, configuration
- `inclusion` ← projection, transverse, preserve, locations, append, extension, lists
- `count` ← projection, transverse, preserve, locations, append, extension, strip, shift, cost, configuration, lists, inclusion
- `partition` ← projection, transverse, preserve, locations, append, extension, lists, inclusion, budget
- `triangle` ← projection, transverse, preserve, locations, append, extension, strip, shift, cost, configuration, lists, inclusion
