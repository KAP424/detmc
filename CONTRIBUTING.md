# 参与贡献

感谢你愿意参与 `detmc`。本项目研究的是符号问题通道的搜索与 Lean 形式化核验，欢迎 issue、反例、文档修正和 PR。

## 环境准备

需要：

- [elan](https://github.com/leanprover/elan)：`lake` 会自动按 [`lean-toolchain`](lean-toolchain) 安装 Lean；
- Python 3.8+（跑 `signfree` 精确搜索只需标准库；跑测试建议 Python 3.11）；
- 做数值交叉验证或跑测试时安装开发依赖：`python -m pip install -r requirements-dev.txt`。

新克隆的仓库先拉取 Mathlib 预编译缓存，再构建：

```sh
git clone https://github.com/KAP424/detmc.git
cd detmc
lake exe cache get
lake build
```

## 提交前自检

CI 会跑下面这些检查；本地至少把与改动相关的部分跑通：

```sh
lake env lean Audit.lean
lake env lean Tests/Kramers.lean
python -m pytest -q Tests
```

完整回归会实际调用 Lean 来检查被篡改的系数和错误的不存在性断言，约需 10 分钟：

```sh
# POSIX shell
DETMC_LEAN=1 python -m pytest -q Tests
```

```powershell
# PowerShell
$env:DETMC_LEAN='1'; python -m pytest -q Tests
```

对应的 CI 配置见 [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)。

## PR 约定

- 从 `main` 新建分支，保持改动聚焦；一次 PR 只做一件事。
- 说明**为什么改、改了什么、怎么验证的**；若改变搜索域、证书语义或公理清单，请先开 issue 讨论。
- 新增或修改 Lean 证明后，确认没有留下 `sorry`、没有引入未讨论的公理，并跑 `lake env lean Audit.lean`。
- 改动求解器或数值核验时，补充或更新 `Tests/` 下对应的回归测试。
- 不要提交 `.lake/` 等构建产物；只有确实改了依赖时才更新 [`lake-manifest.json`](lake-manifest.json)。
- `experiments/`、`tmp_lower/`、`ScratchCar/` 是研究过程记录，不是稳定 API；修改它们时请在 PR 中说明上下文。

提交贡献即表示你同意按本仓库的 [Apache License 2.0](LICENSE) 授权你的贡献。讨论请保持友善、对事不对人。
