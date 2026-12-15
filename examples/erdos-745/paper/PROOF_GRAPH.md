# 证明依赖图

Erdős #745 · 从 Aldous 推论 2 到第二大分量的临界阶

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["model · definition"]
    N1["excursions · reference"]
    N2["second · lemma"]
    N3["critical · theorem"]:::target
    N0 -.-> N1
    N0 -.-> N2
    N1 --> N2
    N0 -.-> N3
    N2 --> N3
    classDef target stroke-width:3px
```
