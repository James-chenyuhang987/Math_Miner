# 证明依赖图

Erdős #733 · 删去低例外点子族后仍保留归一化对数渐近

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["part-log-limit · reference"]
    N2["part-one-le · reference"]
    N3["subset-lists · reference"]
    N4["sandwich · reference"]
    N5["incidence-core · reference"]
    N6["core-inj · reference"]
    N7["evaluate · reference"]
    N8["difference-zero · reference"]
    N9["transfer · reference"]
    N10["g-scale · reference"]
    N11["div-scale · reference"]
    N12["core-sum · reference"]
    N13["bundle-count · lemma"]
    N14["sum-le · lemma"]
    N15["long-lower · lemma"]
    N16["long-back · lemma"]
    N17["pack · lemma"]
    N18["cutoff-bounds · lemma"]
    N19["cutoff-rate · theorem"]:::target
    N20["seed-large · lemma"]
    N21["seed-limit · lemma"]
    N22["twice-small · lemma"]
    N23["extend-zero · lemma"]
    N24["partition-scale · lemma"]
    N25["cost-log · lemma"]
    N26["light-split · lemma"]
    N27["gap · theorem"]:::target
    N28["seed-fraction · lemma"]
    N29["bundle-le · lemma"]
    N30["bundle-lower · lemma"]
    N31["mod-recover · lemma"]
    N32["long-sum · lemma"]
    N33["room-left · theorem"]:::target
    N34["budget-large · lemma"]
    N35["uniformize · lemma"]
    N36["pick-size · lemma"]
    N37["budget-fraction · lemma"]
    N38["secondary · lemma"]
    N39["bundle-sum · lemma"]
    N40["recover-all · theorem"]:::target
    N41["cost-limit · theorem"]:::target
    N42["code-exists · lemma"]
    N43["light-upper · theorem"]:::target
    N44["finite-sum · theorem"]:::target
    N45["combined · lemma"]
    N46["half · theorem"]:::target
    N47["eventual · lemma"]
    N48["abundance · theorem"]:::target
    N49["floor-difference · lemma"]
    N50["uniform-abundance · theorem"]:::target
    N51["same-rate · theorem"]:::target
    N52["limit-transfer · theorem"]:::target
    N53["share-log · theorem"]:::target
    N54["share-lower · theorem"]:::target
    N55["uniform-share · theorem"]:::target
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
    N1 --> N24
    N0 -.-> N25
    N2 --> N25
    N0 -.-> N26
    N4 --> N26
    N0 -.-> N27
    N7 --> N27
    N0 -.-> N28
    N11 --> N28
    N0 -.-> N29
    N13 --> N29
    N0 -.-> N30
    N13 --> N30
    N0 -.-> N31
    N13 --> N31
    N0 -.-> N32
    N12 --> N32
    N3 --> N32
    N14 --> N32
    N0 -.-> N33
    N19 --> N33
    N11 --> N33
    N0 -.-> N34
    N20 --> N34
    N0 -.-> N35
    N23 --> N35
    N0 -.-> N36
    N27 --> N36
    N0 -.-> N37
    N11 --> N37
    N28 --> N37
    N0 -.-> N38
    N11 --> N38
    N24 --> N38
    N28 --> N38
    N20 --> N38
    N0 -.-> N39
    N29 --> N39
    N14 --> N39
    N0 -.-> N40
    N16 --> N40
    N31 --> N40
    N0 -.-> N41
    N37 --> N41
    N34 --> N41
    N25 --> N41
    N19 --> N41
    N24 --> N41
    N38 --> N41
    N0 -.-> N42
    N30 --> N42
    N39 --> N42
    N5 --> N42
    N15 --> N42
    N32 --> N42
    N17 --> N42
    N0 -.-> N43
    N42 --> N43
    N6 --> N43
    N40 --> N43
    N4 --> N43
    N3 --> N43
    N0 -.-> N44
    N26 --> N44
    N43 --> N44
    N9 --> N44
    N0 -.-> N45
    N18 --> N45
    N44 --> N45
    N33 --> N45
    N0 -.-> N46
    N45 --> N46
    N41 --> N46
    N25 --> N46
    N10 --> N46
    N36 --> N46
    N4 --> N46
    N28 --> N46
    N20 --> N46
    N22 --> N46
    N0 -.-> N47
    N10 --> N47
    N46 --> N47
    N4 --> N47
    N28 --> N47
    N20 --> N47
    N21 --> N47
    N0 -.-> N48
    N47 --> N48
    N46 --> N48
    N0 -.-> N49
    N47 --> N49
    N0 -.-> N50
    N48 --> N50
    N35 --> N50
    N0 -.-> N51
    N8 --> N51
    N49 --> N51
    N0 -.-> N52
    N51 --> N52
    N0 -.-> N53
    N46 --> N53
    N51 --> N53
    N4 --> N53
    N0 -.-> N54
    N46 --> N54
    N4 --> N54
    N53 --> N54
    N0 -.-> N55
    N54 --> N55
    N35 --> N55
    classDef target stroke-width:3px
```

## Lean 任务

- `bundle` ← 无待完成的上游任务
- `pack` ← 无待完成的上游任务
- `cutoff` ← 无待完成的上游任务
- `seed` ← 无待完成的上游任务
- `gap` ← 无待完成的上游任务
- `extend` ← 无待完成的上游任务
- `cost` ← bundle
- `residue` ← bundle
- `high` ← bundle
- `budget` ← seed
- `part` ← seed
- `decode` ← bundle, residue, high
- `price` ← cutoff, seed, budget, part
- `encode` ← bundle, cost, residue, high, decode, pack
- `classify` ← bundle, cost, residue, high, decode, pack, encode
- `room` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff
- `compare` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap
- `abundant` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap, compare
- `floor` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap, compare, abundant
- `transfer` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap, compare, abundant, floor
- `ratio` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap, compare, abundant, floor, transfer
- `uniform` ← bundle, cost, residue, high, decode, pack, encode, classify, cutoff, seed, budget, room, part, price, gap, compare, abundant, floor, transfer, ratio, extend
