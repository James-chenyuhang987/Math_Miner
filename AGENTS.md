# Math Miner 项目维护

每次完成一批证明、框架或文档更新时，同步记录日志。按新加坡日期在 `updates/` 新增 `YYYY-MM-DD-NN-short-name.md`，批次号接续上一条，跨日不归零。保留旧记录，后续更正链接到原批次。

写清改动及原因、实际验证、剩余限制和相关文件。区分数学草稿、Lean 单文件编译和 Math Miner 整案验收。将详记追加到 `updates/README.md`，把一句话摘要及链接放到 `CHANGELOG.md` 对应日期的最前面。

可用 `python3 scripts/record_update.py` 同步创建详记、两份索引和案例查阅表，用法见 `updates/README.md`。新增验收案例时，在详记链接到对应的 `../verified/<案例>/receipt.json`。可重复使用 `--case` 附上已核对的回执。更正时保留原详记和原摘要，在新批次说明更正原因。

可用 `python3 scripts/check_updates.py --since HEAD` 比对本地改动和新增详记，核对旧批次是否保留。普通源码副本可省略 `--since HEAD`。

有暂存的改动时，可用 `python3 scripts/check_updates.py --staged --since-last --archives` 核对准备提交的版本，避免漏掉详记、索引或验收文件。此命令不修改 Git 暂存区。

同一提交前连续工作时，每批续写后用 `python3 scripts/check_updates.py --since-last` 检查最近一次记录后是否又有文件变动。该选项使用第 35 批起工具写入的本地文件摘要。

加 `--archives` 可离线核对全部验收归档和详记中的工具生成回执表，结果与实际运行 Lean 的验收分开报告。

运行 `python3 -m unittest discover -s tests -p test_changelog.py -v` 核对记录。涉及代码或证明时另跑对应的测试和验收。
