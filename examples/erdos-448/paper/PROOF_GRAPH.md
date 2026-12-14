# 证明依赖图

Erdős #448 · 1981 年原文的证明路径（数学蓝图）

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["occupancy · definition"]
    N1["lemma-1 · reference"]
    N2["multiplicative-mean · lemma"]
    N3["regular-divisors · lemma"]
    N4["prop-1 · lemma"]
    N5["prop-2 · lemma"]
    N6["prop-3 · lemma"]
    N7["prop-4 · lemma"]
    N8["balance · lemma"]
    N9["theorem-1 · theorem"]:::target
    N10["negative · theorem"]:::target
    N1 --> N2
    N0 -.-> N3
    N1 --> N3
    N0 -.-> N4
    N3 --> N4
    N3 --> N5
    N5 --> N6
    N2 --> N6
    N5 --> N7
    N6 --> N7
    N4 --> N8
    N7 --> N8
    N0 -.-> N9
    N8 --> N9
    N0 -.-> N10
    N9 --> N10
    classDef target stroke-width:3px
```
