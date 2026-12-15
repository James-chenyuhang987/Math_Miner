# 证明依赖图

Nie 2026 · 定理 1.2 的原论文路线与尚未形式化的估计

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["projective · definition"]
    N1["efficient · reference"]
    N2["janson · reference"]
    N3["density · lemma"]
    N4["hypergraph · lemma"]
    N5["hitting · lemma"]
    N6["containers · lemma"]
    N7["union · lemma"]
    N8["theorem · theorem"]:::target
    N0 -.-> N1
    N0 -.-> N2
    N0 -.-> N3
    N0 -.-> N4
    N1 --> N4
    N0 -.-> N5
    N2 --> N5
    N0 -.-> N6
    N4 --> N6
    N0 -.-> N7
    N6 --> N7
    N5 --> N7
    N0 -.-> N8
    N3 --> N8
    N7 --> N8
    classDef target stroke-width:3px
```
