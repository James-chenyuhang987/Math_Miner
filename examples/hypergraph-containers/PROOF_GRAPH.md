# 证明依赖图

Campos–Samotij 超图容器定理 A

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["mass-nn · lemma"]
    N2["mass-mono · lemma"]
    N3["const-pos · lemma"]
    N4["const-mul · lemma"]
    N5["const-small · lemma"]
    N6["no-old · lemma"]
    N7["move-refines · lemma"]
    N8["move-free · lemma"]
    N9["top-in-out · lemma"]
    N10["link-mass · lemma"]
    N11["link-sub · lemma"]
    N12["uniform-start · lemma"]
    N13["small-count · theorem"]:::target
    N14["mass-union · lemma"]
    N15["heavy-edge · lemma"]
    N16["tail-layer · lemma"]
    N17["reject-layer · lemma"]
    N18["clean-next · lemma"]
    N19["fewer · theorem"]:::target
    N20["cert-before · lemma"]
    N21["yes-free · lemma"]
    N22["no-free · lemma"]
    N23["out-cert · lemma"]
    N24["yes-mass · lemma"]
    N25["mass-cover · lemma"]
    N26["final-mass · lemma"]
    N27["light-move · lemma"]
    N28["yes-fresh · lemma"]
    N29["no-fresh · lemma"]
    N30["blocked-mass · lemma"]
    N31["upper-mass · lemma"]
    N32["terminal · lemma"]
    N33["yes-light · lemma"]
    N34["no-light · lemma"]
    N35["choose-query · lemma"]
    N36["lost · lemma"]
    N37["gain · theorem"]:::target
    N38["pay · lemma"]
    N39["decode-step · lemma"]
    N40["descend · lemma"]
    N41["stable · theorem"]:::target
    N42["theorem-a · theorem"]:::target
    N43["containers · theorem"]:::target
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
    N1 --> N14
    N0 -.-> N15
    N3 --> N15
    N0 -.-> N16
    N3 --> N16
    N2 --> N16
    N0 -.-> N17
    N5 --> N17
    N2 --> N17
    N0 -.-> N18
    N6 --> N18
    N0 -.-> N19
    N7 --> N19
    N6 --> N19
    N0 -.-> N20
    N7 --> N20
    N0 -.-> N21
    N8 --> N21
    N0 -.-> N22
    N8 --> N22
    N0 -.-> N23
    N9 --> N23
    N0 -.-> N24
    N10 --> N24
    N0 -.-> N25
    N2 --> N25
    N14 --> N25
    N0 -.-> N26
    N2 --> N26
    N14 --> N26
    N0 -.-> N27
    N11 --> N27
    N2 --> N27
    N14 --> N27
    N0 -.-> N28
    N15 --> N28
    N0 -.-> N29
    N15 --> N29
    N0 -.-> N30
    N4 --> N30
    N3 --> N30
    N25 --> N30
    N9 --> N30
    N0 -.-> N31
    N4 --> N31
    N3 --> N31
    N25 --> N31
    N0 -.-> N32
    N26 --> N32
    N23 --> N32
    N0 -.-> N33
    N27 --> N33
    N16 --> N33
    N28 --> N33
    N0 -.-> N34
    N27 --> N34
    N29 --> N34
    N17 --> N34
    N0 -.-> N35
    N30 --> N35
    N15 --> N35
    N0 -.-> N36
    N25 --> N36
    N6 --> N36
    N31 --> N36
    N0 -.-> N37
    N36 --> N37
    N2 --> N37
    N0 -.-> N38
    N4 --> N38
    N37 --> N38
    N28 --> N38
    N24 --> N38
    N0 -.-> N39
    N20 --> N39
    N37 --> N39
    N1 --> N39
    N22 --> N39
    N29 --> N39
    N38 --> N39
    N21 --> N39
    N0 -.-> N40
    N35 --> N40
    N18 --> N40
    N39 --> N40
    N19 --> N40
    N29 --> N40
    N34 --> N40
    N32 --> N40
    N28 --> N40
    N33 --> N40
    N0 -.-> N41
    N3 --> N41
    N40 --> N41
    N12 --> N41
    N0 -.-> N42
    N41 --> N42
    N0 -.-> N43
    N13 --> N43
    N42 --> N43
    classDef target stroke-width:3px
```

## Lean 任务

- `mass` ← 无待完成的上游任务
- `constant` ← 无待完成的上游任务
- `fresh` ← 无待完成的上游任务
- `link` ← 无待完成的上游任务
- `initial` ← 无待完成的上游任务
- `size` ← 无待完成的上游任务
- `stop` ← mass
- `invariant` ← mass
- `tail` ← mass, constant
- `reject` ← mass, constant
- `move` ← fresh
- `free` ← fresh
- `loss` ← mass, constant, fresh
- `terminal` ← mass, stop
- `find` ← mass, constant, stop
- `gain` ← mass, constant, fresh, loss
- `query` ← mass, constant, stop, find
- `new-edges` ← constant, find
- `preserve` ← mass, constant, find, new-edges, tail, reject, invariant
- `pay` ← mass, constant, fresh, find, new-edges, link, loss, gain
- `decode` ← mass, constant, fresh, move, find, new-edges, free, link, loss, gain, pay
- `recursion` ← mass, constant, fresh, move, stop, terminal, find, query, new-edges, free, link, tail, reject, invariant, preserve, loss, gain, pay, decode
- `stable` ← mass, constant, fresh, move, stop, terminal, find, query, new-edges, free, link, tail, reject, invariant, preserve, loss, gain, pay, decode, recursion, initial
- `main` ← mass, constant, fresh, move, stop, terminal, find, query, new-edges, free, link, tail, reject, invariant, preserve, loss, gain, pay, decode, recursion, initial, stable
- `count` ← mass, constant, fresh, move, stop, terminal, find, query, new-edges, free, link, tail, reject, invariant, preserve, loss, gain, pay, decode, recursion, initial, stable, main, size
