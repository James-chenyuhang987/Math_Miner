# 2026-12-15 · 35 · 在同一次提交前逐批核对文件变化

[使用说明](README.md#连续多批还没提交时) · [文件摘要](../scripts/update_snapshot.py) · [续写工具](../scripts/record_update.py) · [核对工具](../scripts/check_updates.py) · [测试](../tests/test_changelog.py)

## 解决的问题

在临时仓库中连续修改同一份 Lean 文件，只给第一次改动写日志。[第 33 批的 Git 对照](2026-12-15-33-check-updates.md)会看到一个项目文件有变动、已有一批新增详记，无法发现第二轮遗漏。现在可单独核对相对最近一批的变化。

## 如何使用

- 从本批开始，续写工具在新 Markdown 末尾的隐藏注释中记录各目录的 SHA-256 摘要，包含此前详记、本批正文和两份索引。不会给旧详记补写注释。
- `python3 scripts/check_updates.py --since-last` 报告自最新一批以来哪些范围发生了变动。检查不依赖 Git，也可以与 `--since HEAD` 一起用。续写前还会复核先前详记的摘要，防止把改写的旧记录当作新起点。
- 日期、连续编号、后续引用和回执链接照常检查。未来更正会另开一批并指回被更正的原文。

## 实际验证与限制

23 项日志测试、全量 70 项回归通过。新增测试覆盖同一提交前多轮修改、无 Git 副本、文件改名、索引和未提交详记被改写、构建缓存及符号链接。测试还核对了上一次摘要缺失时的提示。

文件摘要只用于发现差异，既不能验证文字涵盖了每个改动，也不能代替验收或签名。检查范围见使用说明，隐藏的构建目录与 Python 编译缓存不计入。正文仍需在每批工作完成时撰写。此批没有新增 Lean 目标。

<!-- math-miner-snapshot-v1 {"docs":"4e829717c27778037f99213415ec4d8f42f889eb548c7001acc7b7696b5e9116","examples":"4552f757c3713507ffee66eb85ecdbd0241cb3ef5c827a08cc24033d4a3a7e4b","indexes":"14876b0c7adb51f65ea6d27deecc5448a317993881b09f4feac743cedda3bfaa","math_miner":"fc2b2cf42452ed69713cd26186574c17fe5b332dcbf28670658cad4eae079abe","root":"463e714f2bdf0451f76abf644673eefa8924c080fd60f96f9673669d356c83e7","scripts":"8efcd3a5903616c7f566f40095b98d080b949ad273fc2d92c1f885fe93a07bd8","tests":"132324b04c6a670d06e456f51abd9fcd2a552cb537b92a09d1113fdb2d5158bb","updates":"fc52107f86b175f7f1074f79c9685a5bede9f577255fc8686c2f5abb53adbec9","verified":"a0269ab308ac03cfaadbe50ac019ec185335414ac93c41983c54cada47fbcc53"} -->
