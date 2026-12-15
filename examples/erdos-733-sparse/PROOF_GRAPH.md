# 证明依赖图

Erdős #733 · 允许稀少例外点的列表增长常数

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["rich-lines · reference"]
    N2["bucket-card · reference"]
    N3["profile-support · reference"]
    N4["bucket-product · reference"]
    N5["nat-card-capped-dyadic-multisets-le · reference"]
    N6["encode-capped-dyadic-multiset-injective · reference"]
    N7["finite-both · reference"]
    N8["core-inj · reference"]
    N9["part-log-limit · reference"]
    N10["part-one-le · reference"]
    N11["sandwich · reference"]
    N12["evaluate · reference"]
    N13["value · reference"]
    N14["cover · lemma"]
    N15["bad-set · theorem"]:::target
    N16["cut-count · lemma"]
    N17["regular-sum · lemma"]
    N18["divide-room · lemma"]
    N19["save-partition · lemma"]
    N20["scale-le · lemma"]
    N21["cap-alternative · lemma"]
    N22["cut-core · lemma"]
    N23["room-upper · lemma"]
    N24["small-error · lemma"]
    N25["sqrt-fraction · lemma"]
    N26["bin-size · lemma"]
    N27["edge-tendsto · lemma"]
    N28["often-large · lemma"]
    N29["zero-family · theorem"]:::target
    N30["full-family · theorem"]:::target
    N31["compare-counts · theorem"]:::target
    N32["not-cheap · theorem"]:::target
    N33["charge · theorem"]:::target
    N34["scaled-rich · theorem"]:::target
    N35["money-bound · lemma"]
    N36["proportion · lemma"]
    N37["uniform-lower · lemma"]
    N38["expensive-cap · lemma"]
    N39["money-eventually · lemma"]
    N40["save-bins · lemma"]
    N41["package · lemma"]
    N42["card-codes · lemma"]
    N43["finite-bound · theorem"]:::target
    N44["rate-bound · lemma"]
    N45["uniform-upper · theorem"]:::target
    N46["sparse-limit · theorem"]:::target
    N47["floor-upper · lemma"]
    N48["fixed-limit · theorem"]:::target
    N49["sqrt-limit · theorem"]:::target
    N50["criterion · theorem"]:::target
    N51["concentration · theorem"]:::target
    N52["dichotomy · lemma"]
    N53["alternative-iff · theorem"]:::target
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
    N4 --> N26
    N5 --> N26
    N0 -.-> N27
    N12 --> N27
    N0 -.-> N28
    N11 --> N28
    N13 --> N28
    N0 -.-> N29
    N14 --> N29
    N0 -.-> N30
    N14 --> N30
    N0 -.-> N31
    N14 --> N31
    N7 --> N31
    N11 --> N31
    N0 -.-> N32
    N16 --> N32
    N0 -.-> N33
    N18 --> N33
    N17 --> N33
    N0 -.-> N34
    N1 --> N34
    N20 --> N34
    N0 -.-> N35
    N10 --> N35
    N23 --> N35
    N0 -.-> N36
    N31 --> N36
    N0 -.-> N37
    N31 --> N37
    N11 --> N37
    N13 --> N37
    N0 -.-> N38
    N2 --> N38
    N21 --> N38
    N32 --> N38
    N34 --> N38
    N0 -.-> N39
    N35 --> N39
    N9 --> N39
    N0 -.-> N40
    N38 --> N40
    N3 --> N40
    N0 -.-> N41
    N33 --> N41
    N22 --> N41
    N40 --> N41
    N19 --> N41
    N0 -.-> N42
    N8 --> N42
    N14 --> N42
    N6 --> N42
    N41 --> N42
    N0 -.-> N43
    N26 --> N43
    N42 --> N43
    N0 -.-> N44
    N31 --> N44
    N43 --> N44
    N10 --> N44
    N0 -.-> N45
    N27 --> N45
    N39 --> N45
    N44 --> N45
    N24 --> N45
    N0 -.-> N46
    N31 --> N46
    N11 --> N46
    N45 --> N46
    N13 --> N46
    N0 -.-> N47
    N45 --> N47
    N0 -.-> N48
    N46 --> N48
    N0 -.-> N49
    N46 --> N49
    N25 --> N49
    N0 -.-> N50
    N14 --> N50
    N46 --> N50
    N0 -.-> N51
    N47 --> N51
    N36 --> N51
    N0 -.-> N52
    N51 --> N52
    N28 --> N52
    N0 -.-> N53
    N52 --> N53
    N37 --> N53
    classDef target stroke-width:3px
```

## Lean 任务

- `family` ← 无待完成的上游任务
- `meaning` ← 无待完成的上游任务
- `split` ← 无待完成的上游任务
- `charge` ← 无待完成的上游任务
- `part` ← 无待完成的上游任务
- `scale` ← 无待完成的上游任务
- `bin-size` ← 无待完成的上游任务
- `scale-room` ← 无待完成的上游任务
- `rich` ← scale
- `limit-room` ← scale-room
- `buckets` ← split, scale, rich
- `encode` ← split, charge, part, scale, rich, buckets
- `product` ← family, split, charge, part, scale, rich, buckets, encode, bin-size
- `rate` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size
- `uniform` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate
- `limit` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate, uniform
- `ratio` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate, uniform
- `root` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate, uniform, limit
- `alternative` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate, uniform, ratio
- `converse` ← family, split, charge, part, scale, rich, buckets, encode, product, bin-size, scale-room, limit-room, rate, uniform, ratio, alternative
