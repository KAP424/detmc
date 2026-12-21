# uvj-psd：class-0 Gram 通道的 Lean 上界（第三阶段）

日期：2026-12-21。状态：**class-0 字面量 Gram 通道的上界已在 Lean 中通过**；下界与
“字面量 pair/diag 表 ↔ 原始 Fock/CAR 的 `Q` 乘积”的完整桥接**尚未形式化**。
本报告只陈述实际通过的命题；旧报告 `uvj-gram.md`、`uvj-verification.md` 保持原样，
不把它们升级为已形式化结论。

## 1. 正式结论

相关文件：

- [Detmc/UVJGramUpper.lean](../Detmc/UVJGramUpper.lean)：本阶段主文件（新增）。
- [Detmc/UVJGramTargetBridge.lean](../Detmc/UVJGramTargetBridge.lean)：目标表桥接（新增）。
- [Detmc/UVJGramFacts.lean](../Detmc/UVJGramFacts.lean)：有限字面量表检查（既有）。
- [Detmc/UVJRayCone.lean](../Detmc/UVJRayCone.lean)：`RayCond` / `RayRegion`（既有）。
- [Detmc/UVJGramBridge.lean](../Detmc/UVJGramBridge.lean)：`toFock` 与 `opInner`（既有）。
- [Detmc/UVJGramDefs.lean](../Detmc/UVJGramDefs.lean)：Fock/CAR 原始定义（既有，未改）。

`Hchan` 按以下字面量通道定义（`diagPL/diagML/pairP0/pairM0` 见
`UVJGramLiterals.lean` / `UVJGramData.lean`）：

```lean
def Hchan (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ) : Fock.Op :=
  (∑ i : Fin 6, Gp i i • diagPF i)
  + (2 : ℝ) • (∑ i : Fin 6, ∑ j : Fin 6, Gp i j • pairPF i j)
  + (∑ j : Fin 10, Gm j j • diagMF j)
  + (2 : ℝ) • (∑ i : Fin 10, ∑ j : Fin 10, Gm i j • pairMF i j)
```

其中 `pairP0` / `pairM0` 只在严格上三角 `i < j` 非零（对角为 0），因子 `2`
把严格上三角的对称通道写成 `G` 上的有序双和形式。对 PSD 的 `G`，矩阵本身对称；
本阶段不做“`Hchan` 等于某个另行定义的全序 Gram 双和”的额外等式证明，直接把上述
`Hchan` 当作 class-0 字面通道（这也是 `opInner_test_Hchan` 使用的定义）。

主定理（两种等价的目标写法）：

```lean
theorem upper_of_gram (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModel U V J) :
    ∀ f : Fin 16, facetIneq U V J f

theorem class0_upper (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModel U V J) :
    DQMC.UVJRay.RayCond U V J
```

`interactionModel` 用字面量目标表 `tgtL`：

```lean
def interactionModel (U V : ℝ) (J : Fin 3 → ℝ) : Fock.Op :=
  U • tgtF 1 + V • tgtF 2 + J 0 • tgtF 3 + J 1 • tgtF 4 + J 2 • tgtF 5
```

另给出用**原始 Fock/CAR 目标定义** `tgtQ` 写的版本：

```lean
theorem class0_upper_Q (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModelQ U V J) :
    DQMC.UVJRay.RayCond U V J
```

其中 `interactionModelQ` 用 `tgtFQ b := toFock (tgtQ b)`。该版本由
`targetBridge` 中的 `tgtL_eq_tgtQ : ∀ b : Fin 6, tgtL b = tgtQ b` 证明
`interactionModelQ = interactionModel` 后回到 `class0_upper`。但 **`Hchan` 里的
`diagPF/diagMF/pairPF/pairMF` 仍是字面量表**（见 §3 的缺口）。

`DQMC.UVJRay.RayCond U V J` 是：

```lean
(∀ i, 4 * V ≤ J i) ∧
(∀ i j, i ≠ j → 0 ≤ J i + J j) ∧
4 * |U| ≤ (∑ i, J i) - 4 * V ∧
4 * |U| ≤ (∑ i, J i) - 12 * V ∧
∀ i, 4 * |U| ≤ (∑ i, J i) - 4 * V + 2 * J i
```

`UVJRayCone.ray_region_iff : RayRegion U V J ↔ RayCond U V J`（既有定理），所以
`class0_upper` 也直接给出 `RayRegion U V J`。

## 2. 证明链

1. **Fock/内积桥**（既有 `UVJGramBridge`）：`toFock : CMat 16 → Fock.Op` 是
   `ofQFin` 后接 `Matrix.reindexRingEquiv`；`opInner_toFock` 给出
   `opInner (toFock A) (toFock B) = innerQ A B`。于是字面量矩阵的有限有理计算
   可以直接作为 Fock 算符上的实内积。
2. **有限表**（`UVJGramFacts`，全部用 `native_decide` 加显式 `Decidable` 实例）：
   - `gramL_eq`：6×6 个 `innerQ tgtL (tgtL)` 条目（36）；
   - `tgtDiagP_eq`：6×6 个目标-对角 P 条目（36）；
   - `tgtDiagM_eq`：6×10 个目标-对角 M 条目（60）；
   - `pairP0_zero`：6×6×6 个目标-反对角 P 配对为零（216）；
   - `pairM0_zero`：6×10×10 个目标-反对角 M 配对为零（600）。

   由此得到 `testMat_target`、`testMat_diagP`、`testMat_diagM`、
   `testMat_pairP0`、`testMat_pairM0`；再由 `wPM`/`wMM` 的非负性
   （`wPM_nonneg`、`wMM_nonneg`，标量 `norm_num`）得到
   `opInner (testF f) (Hchan Gp Gm)` 等于十六个 `facetIneq` 右侧的表达式。
3. **PSD 对角非负**：`hGp.diag_nonneg`、`hGm.diag_nonneg` 给出 Gram 对角 ≥ 0。
   `upper_of_gram` 用 `hH` 把 `opInner (testF f) (Hchan Gp Gm)` 换成
   `opInner (testF f) (interactionModel U V J)`，展开为 `facetIneq` 的右侧，
   用 `linarith` 得 `∀ f, facetIneq U V J f`。
4. **十六个 facet 到 `RayCond`**：`rayCond_of_facetIneq` 对 `facetM` 的 16 行做
   `norm_num [facetIneq, facetM]` 后逐个线性化：
   - 行 0–2：`4V ≤ J_i`；
   - 行 3–5：`0 ≤ J_i + J_j`（非对角用 `add_swap_nonneg` 处理反向）；
   - 行 6–9：`±4U ≤ s - 4V`、`±4U ≤ s - 12V`，其中
     `s = ∑ i, J i = J 0 + J 1 + J 2`；
   - 行 10–15：`±4U ≤ s - 4V + 2 J_i`；
   最后行 6–15 用 `abs_bound_of_two` 合并成 `4|U| ≤ ...`。
5. `class0_upper` 只需调用 `rayCond_of_facetIneq` 与 `upper_of_gram`。

## 3. 公理审计（实际输出）

`class0_upper` 依赖：

```text
propext, Classical.choice, Quot.sound,
DQMC.UVJGram.gramL_eq._native.native_decide.ax_1_1,
DQMC.UVJGram.pairM0_zero._native.native_decide.ax_1_1,
DQMC.UVJGram.pairP0_zero._native.native_decide.ax_1_1,
DQMC.UVJGram.tgtDiagM_eq._native.native_decide.ax_1_1,
DQMC.UVJGram.tgtDiagP_eq._native.native_decide.ax_1_1
```

`class0_upper_Q` 在上面的基础上再依赖：

```text
DQMC.UVJGram.tgtL_eq_tgtQ._native.native_decide.ax_1_1
```

`tgtL_eq_tgtQ`、`testMat_eq_testQ` 各自依赖标准三公理加
`tgtL_eq_tgtQ._native.native_decide.ax_1_1`。
`rayCond_of_facetIneq` 与 `facetM_eq_sum` 只依赖
`propext, Classical.choice, Quot.sound`。

因此本阶段**不能**声称上界只依赖 `propext/Classical.choice/Quot.sound`：
五张（加上目标桥接共六张）`native_decide` 表各自引入一条编译器信任公理。
这些公理不是额外的数学假设，但在依赖审计中必须如实列出；若将来要求去掉
`native_decide`，需要把这些有限表改成内核 `decide`（当前 `UVJGramFacts` 的
构造耗时约 7 分钟，且 linter 会提示 `native_decide` 不在 Mathlib 风格内）。

## 4. 尚未完成的部分（限定结论）

1. **字面量 pair/diag 到原始 `Q` 乘积的桥接未形式化。**
   - 已证 `tgtL_eq_tgtQ : ∀ b : Fin 6, tgtL b = tgtQ b` 与
     `testMat_eq_testQ : ∀ f, testMat f = testQ f`（`UVJGramTargetBridge`）。
   - 未证（也没有在最终构建里声明）字面量
     `diagPL i = -(Q_plus_i)^2`、`diagML j = (Q_minus_j)^2`、
     `pairP0 i j = -(1/2){Q_plus_i,Q_plus_j}`（`i<j`）、
     `pairM0 i j = +(1/2){Q_minus_i,Q_minus_j}`（`i<j`）。
     这些等式在 Python 精确模型中有对应的有理计算，但 Lean 中尚未写成定理；
     其中乘积展开在当前 `native_decide` 下逐条很慢，未纳入本次构建。
   - 因而 `class0_upper_Q` 只是把**相互作用**换成了原始 `tgtQ` 的目标表；
     **通道本身**仍使用字面量 `diagPL/diagML/pairP0/pairM0`，不能声称已成为
     “原始 Fock/CAR 的 `Q` 算符乘积定义下的完全形式化上界”。
2. **下界/充分性未形式化。** 本阶段没有证明
   `RayCond U V J → ∃ Gp Gm, Gp.PosSemidef ∧ Gm.PosSemidef ∧
   Hchan Gp Gm = interactionModel U V J`，也没有构造 `UVJ.Region/Fits`
   或 `UVJ.Witness` 的 Gram 见证。故只有必要的上界方向，不是充要性。
3. **`Hchan` 的物理通道解释仍有定义层选择。** 当前 `Hchan` 是严格上三角
   `pairP0/pairM0` 加因子 2 的字面形式；PSD 时 Gram 对称，但本阶段没有额外证明
   “这个字面通道等于某个全序 Gram 双和”。杜撰/不声称更强的物理定理会超出 Lean
   已经检查的内容。
4. **DQMC 路径积分/符号问题**没有在 Lean 中形式化；这里证明的是相互作用系数
   `(U,V,J)` 的代数射线条件 `RayCond`，不是行列式路径权重的无符号定理。
5. `UVJGramDefs.lean` 头注释仍写着“tables evaluated ... no native_decide trust
   axiom”，这是早期意图描述，与当前 `UVJGramFacts` 的事实不符；本阶段没有修改
   既有模块，报告在此更正说明。

## 5. 机检与复现

在 `D:\lean\detmc` 下：

```powershell
$sw=[Diagnostics.Stopwatch]::StartNew()
lake env lean Detmc/UVJGramUpper.lean
$sw.Elapsed.TotalSeconds
# 2026-12-21 实测：15.6 s（仅 1 条 unused simp 警告）

lake build Detmc.UVJGramUpper
# 2026-12-21 实测：22.3 s（Build completed successfully，18526 jobs）

lake env lean Detmc/UVJGramTargetBridge.lean
# 2026-12-21 实测：57.0 s；lake build：63.7 s
```

永久审计脚本（建议保留在仓库中）：
[Detmc/UVJGramAxioms.lean](../Detmc/UVJGramAxioms.lean)，运行

```powershell
lake env lean Detmc/UVJGramAxioms.lean
```

会打印 §3 的 `#print axioms` 输出。

精确/数值回归：

```powershell
python -m pytest Tests/test_psd_cone.py -q
```

该测试与 `experiments/uvj_psd_cert.json` 的精确有理证书属于**Python 精确计算**
层，不是 Lean 证明；本报告不把 `gram_analysis_class0.npz` 的浮点候选/样本数值
当作证明。浮点候选、精确有理重构与 Lean 定理必须分开标记。

已知 linter 警告（不是错误）：`UVJGramFacts.lean` 的 `native_decide` 风格警告、
未作用域 `maxHeartbeats`、缺模块 docstring；`UVJGramUpper.lean` 的
`opInner_smul_right` 未使用 simp 参数；字面量文件的长行警告；
`UVJGramTargetBridge.lean` 的未使用变量名警告。
