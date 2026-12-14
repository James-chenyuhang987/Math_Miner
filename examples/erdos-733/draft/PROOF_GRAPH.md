# 证明依赖图

Erdős #733 · 线相容序列的计数上界

箭头从前置节点指向使用它的节点。虚线表示陈述依赖，实线表示证明依赖。

```mermaid
flowchart TD
    N0["line-profile · definition"]
    N1["rich-lines · reference"]
    N2["bucket-encoding · lemma"]
    N3["bucket-product · lemma"]
    N4["line-profile-upper · theorem"]:::target
    N0 -.-> N2
    N1 --> N3
    N2 --> N3
    N0 -.-> N4
    N2 --> N4
    N3 --> N4
    classDef target stroke-width:3px
```
