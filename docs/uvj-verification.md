# U–V–XYZ 独立验收记录

2026-12-20，Windows / PowerShell，工程根目录 `D:\lean\detmc`。Lean 4.38.0-rc2、Lake 5.0.0-src+f0762da；Python 3.8.20、NumPy 1.24.3、SciPy 1.10.1、pytest 8.3.5。使用本机已装依赖及 Lake 缓存；工作树没有可引用的 Git HEAD，未做全新克隆或远端 CI 验收。

**结论分三层。** 八平方族有可重放的实数参数充要性、逐构型非负证书与族内排除。扩展键／电流射线在标准类下有独立的 Lean **参数投影**及严格分离例，物理算符仍在有限 Fock 矩阵层核验。全矩阵联合搜索找到非对角 Gram 见证，但本次没有找到只有混合列才能实现的参数点。三者不能互换，也都不构成文献首创证明。

## 1. 构建、审计及复现

从工程根目录运行：

```powershell
lake build
lake build Detmc.UVJRayCone
lake env lean Audit.lean
lake env lean Tests/Kramers.lean
$env:DETMC_LEAN='1'; python -m pytest -q Tests
python -m signfree examples/uvj/density_boundary.json --check --numeric
python -m signfree examples/uvj/repulsive_density.json --check --numeric
python experiments/uvj_gram.py
python verify_car/car_verify.py   # 此命令会重写辅助结果 JSON
```

- 两次构建均退出 0（分别 18,519 和 18,496 个 Lake 任务，含缓存）；有弃用、未用参数和样式警告。[Kramers 回归](../Tests/Kramers.lean)退出 0，包括零权重、非对易乘积以及仅有 $T^2=+1$ 时负行列式的对照。
- 启用 `DETMC_LEAN=1` 的全量测试在收集时包含 **83 项，83 passed，613.82 秒**。其间集成修改了联合 LP 的诊断和回归，并新增 4 个辅助枚举用例；修订后单独重跑 [Gram 回归](../Tests/test_gram_joint.py) 6/6 和[辅助枚举回归](../Tests/test_car_vertices.py) 4/4。前 6 项已含在 83 项内，合计覆盖 87 个不同测试，不是一次运行了 87 项。
- [审计表](../Audit.lean#L23-L71) 为 **35 个不同声明**（第一阶段 16、八平方 19）。逐项 `Lean.collectAxioms` 只得 `propext, Classical.choice, Quot.sound`。在内存副本新增 `axiom localBad : False`，再把依赖它的 `badProxy` 加入清单，经 `lake env lean --stdin` 返回 1，准确指出 `[localBad]`。这个反向测试未改变工程。审计是指定声明的传递依赖检查，不是对全部源文件、编译器或数学库的独立重证。
- [扩展射线](../Detmc/UVJRayCone.lean) 未由上述 35 项覆盖；本次另行导入该模块，逐一执行 `#check` 和 `#print axioms`：`ray_region_iff`、`rayBudget_iff_maxT`、`ray_example_region`、`ray_example_no_witness`、`ray_control_region`、`ray_control_boundary` 均只依赖同三项。建议持续集成显式保留射线构建和审计。

## 2. 八平方：检验的究竟是哪一个模型

按[规范](uvj-spec.md)核对 [Fock 矩阵](../Detmc/Fock.lean#L12-L42)、[密度项与格点生成元](../Detmc/UVJOperators.lean)和[语义证书](../Detmc/UVJCertificate.lean#L84-L141)。自旋用 $\sigma_k/2$，密度不用 $1/2$。未中心化的目标为 $UD+VM+\sum_kJ_kS_{1k}S_{2k}$，$M=n_1n_2$ 在单粒子上为 0，在全满态上为 4。令 $b=\sum(B_k-A_k)$，把 $\lambda N+\sum(A_k\Sigma_k^2-B_k\Delta_k^2)-CN^2+EL^2$ 展开，得到

$$\lambda-b/4-C+E=0,\qquad b/2-2C+2E=U,\qquad -2(C+E)=V,\qquad 2(A_k+B_k)=J_k.$$

因此 $\lambda=U/2+2(C-E)$。生成元取 $-\Delta\tau\lambda I$ 和 $+\Delta\tau t_\perp(\tau_x\otimes I)$。偶的 $N$ 配实场，奇的 $L$ 配虚场；自旋和、差的奇偶分别为 $-d_k,d_k$。对 Hamiltonian 中的平方系数 $g$，标准高斯对应 $z^2/2=-\Delta\tau g$。这与[数值程序](../signfree/uvj_oracle.py#L75-L152)逐生成元的反线性检查一致。

[实数充要性](../Detmc/UVJCone.lean#L124-L176)针对 `Witness` 定义的系数与动能约束：$c=0$ 或 $t_\perp=0$，逐轴 $d_kJ_k\ge0$，$V\le0$，$4|U|\le\sum d_kJ_k-4V$。预算必要性用了 $d_k=\pm1$，不是对任意实 $d$ 的声称。$J=0$ 时相互作用条件为 $V\le-|U|$；$V=0$ 强制 $C=E=0$。证书证明的是这些约束足以重写相互作用；负命题不是从任意 Fock 算符恒等式或任意 HS 算法反推不可行。

**独立精确对照。** 不调用投影公式来判定：每个 $B_k-A_k$ 的区间为 $[-d_kJ_k/2,d_kJ_k/2]$，端点倒置即拒绝。把三个区间相加，检验是否与密度允许的 $[2(U+V),2(U-V)]$ 相交，并另检 $V\le0$ 和动能。取 $J_i\in\{-2,-1,0,1,2\}/3$、$U\in\{-2,-1,-1/2,0,1/2,1,2\}$、$V\in\{-4,-1,0,1,4\}/3$、$t_\perp\in\{0,1/2\}$，共 8,750 个模型 × 4 类。与 [Fraction 搜索](../signfree/uvj.py#L173-L196) **35,000/35,000 一致**，1,185 个正格的展开式、符号和场标签全部匹配。另取 $J_i=1,V=-1,t_\perp=1/2$，令 $U=\pm(7/4+\epsilon)$，$\epsilon=-10^{-18},0,10^{-18}$，内侧和等号接受标准类，外侧排除；六组共 24 个生成命题经 Lean 核验。

**实际 CLI。** 下表各例均跑 `python -m signfree <输入> --check --numeric`，每例返回四条已审计命题；只对正类做数值核验，域外状态是成功产生排除证书，不是程序失败。

| 模型输入 | 可行类别 | 一体修正 |
|---|---|---:|
| [省略 V](../examples/boundary.json) / [显式 V=0](../examples/uvj/exchange_boundary.json) | 0 / 0 | 3/2 |
| [密度预算边界](../examples/uvj/density_boundary.json) | 0 | −1/8 |
| [排斥 V](../examples/uvj/repulsive_density.json) | 无 | 不输出 |
| [仅密度差](../examples/uvj/density_difference.json) | 0, 1, 2, 3 | −1/2 |
| [异号轴，零层间跃迁](../examples/uvj/rotated_density.json) | 1 | 0 |

[生成器](../signfree/uvj_certificate.py#L25-L88)的正命题同时锁定 `Certified` 与 `numberShift` 字面值；负命题否定全部实数见证。[13 个示例及反向测试](../Tests/test_uvj_certificate.py#L109-L154)实跑 Lean：将 $-1/2$ 的修正改成 $+1/2$、改坏自旋系数、把正例伪报为无解，均被拒绝。[数值破坏测试](../Tests/test_uvj_oracle.py)另查密度系数符号、非相容跃迁及奇场相位。JSON 的解析、报告标签和原始模型与命题的一致性不自动由 Lean 保证。数值 oracle 为独立的单 rung CAR 路径比较，不参与精确判定。

## 3. 射线与全矩阵联合搜索

标准类令 $R=\sum_i r_i$，$h,r_i\ge0$，$V'=V-h+R$，$J'_i=J_i-4h-4R+8r_i$。代入可见预算右边变为 $s-4V-8(h+R)$，其中 $s=\sum_iJ_i$。因此投影取 **最大下界** $b=\max(0,V,-\min_iJ_i/4)$，而不是取各预算上界的最大值。配合 $J_i\ge4V$ 和异轴两两和非负，[射线定理](../Detmc/UVJRayCone.lean#L182-L268)给 $4|U|\le s-4V-8b$。这只量化上述实数射线，与附加算符的 HS 及格点证书不同。

- $(U,V,J)=(1,-1,(-8/3,16/3,16/3))$，取 $r_x=2/3$、其余为零，得 $V'=-1/3,J'=(0,8/3,8/3)$。剩余八平方可取 $C=0,E=1/6$，$\lambda'=1/6$，加射线后 $\lambda=\lambda'+h-R=-1/2$。在 $t_\perp=1/2$，标准类违反轴条件，另外三类动能不相容；[形式化分离](../Detmc/UVJRayCone.lean#L278-L314)确实覆盖四类。辅助程序另有 $r_x=1$ 的等价目标见证，不要求见证唯一。
- $(1,1,16/3)$（标量交换表示三轴相等）取 $h=1,r=0$，剩余 $V'=0,J'=4/3$，$\lambda=3/2$；恰在已知边界。$(1,1,4)$ 的射线预算为 0 而 $4|U|=4$，故不属于该射线族；不能据此排除一般算法。

[联合 LP](../experiments/uvj_gram.py#L670-L777) 不调用单列签名作筛选。标准类 6 偶、10 奇，构成 60 个同奇偶对；16 单平方 + 120 混合平方 + 一个自由的 $N$ 位移，删去全零方程后实测为 **105 × 137**，含 44 个虚部方程。原诊断只看实部，少报 24 列；修订后逐列精确复核得到 **128/136** 列单独有残量（8 单、120 混合）。该统计问题未进入联合 LP 约束。四类字典中的 240 对单列诊断不等于联合搜索。

在 $(1,-1,4),t_\perp=1/2$ 读取实际 LP 解，用有理数重构再逐项核验，包括 $\lambda=-1/2$，目标值 $5/16$。按脚本从 0 编号，写 $X_{a,b}=O_aO_b+O_bO_a$。另用 Jordan–Wigner 张量积 $c_j=Z^{\otimes j}\otimes (X+iY)/2\otimes I^{\otimes(3-j)}$ 构造 16 态算符，观察到

$$X_{1,2}=-X_{5,6}=-X_{9,10}=-X_{13,14}\ne0,\qquad 5X_{1,2}+X_{5,6}+X_{9,10}+3X_{13,14}=0.$$

四个交叉算符各有两个非零矩阵元。四对相应的 Gram 非对角元不为零，**算符加权和却消失**；对角替代中 $(5,9)$ 和 $(6,10)$ 仍需分别等权捆绑。原目标甚至已在八平方内。这是表示变化，不是扩区。见[精确回归](../Tests/test_gram_joint.py)。

## 4. 统计、文献与剩余范围

[实验](uvj-gram.md) 300 行，按 $(U,V,J)$ 去重后 296 个目标；标准类取 $t_\perp=1/2$，其余类取 0，跨类合计不是固定非零跃迁下的并集。独立用有理数和各类的 $dJ$ 重算：

| 统计 | 复核数 |
|---|---:|
| 八平方覆盖的唯一目标 / 并集外行 / 并集外唯一目标 | 114 / 186 / 182 |
| 字典浮点可行类格（各类 125、10、9、9） / 可行行 / 可行唯一目标 | 153 / 126 / 126 |
| 标准类判据与字典一致 / 联合 LP 与字典一致 | 300/300；296/296 |
| 仅联合可行 / 仅字典可行 / 未决 | 0 / 0 / 0 |
| 选取并通过精确矩阵重构 / 其中八平方并集外 | 13 / 12 |

逐条读取 13 个输出见证，独立用上述张量积构造，系数统一乘 192 清分母，核对场奇偶、非负权重、跃迁和一体项后的 16×16 矩阵，逐元均一致。13 是筛选后重构数，不是全部可行点数。$(2,-1,(2,-1,-1))$ 是 $t_\perp=0$ 的类 1 八平方换基例，不计作域外。

复查 [Wu–Zhang 原文定位与本项目的归一化](uvj-literature.md#3-已知区域和本次消元的区别)（原文 §V，式 64–69）。12 个域外目标中，仅 11 个可用式 (67) 的 $V-J/4\le U\le V+3J/4$、$U+3V\le3J/4$ 对照：5 个内点、4 个边界、2 个在外；余 1 个各向异性目标不适用。两个外点 $(-1,1/2,4)$ 和 $(-1/2,1/2,3)$ 按该文献对照表取 $h=1/2$，分别取 $(a,b)=(5/12,1/12),(5/24,1/24)$，其余权重为零，即由式 (68) 的已有方向组合实现。**式 (67) 外不等于文献外**。各向异性例也只证明相对指定基准的增量。

脚本实际做路径诊断的三个目标依次为上面的正 $V$ 边界、各向异性分离点、$(-1,1/2,4)$，不是混合回归点。均取标准类、$t_\perp=1/2$、seed 17、64 条路径 × 4 片、步长 $1/8$。最大绝对虚部依次为 `3.646e-14`、`1.011e-14`、`1.471e-14`，最小实部分别约 3.6086、5.4973、3.6813。它们是抽样结果；一般结论允许权重为零。

## 5. 辅助交叉检查与信任边界

验收中发现并反馈：[辅助顶点枚举](../verify_car/car_verify.py#L975-L1047) 原将 $c\cdot x+\mathrm{rhs}=0$ 的增广列写成正号，且限额截断后曾误作排除；对标准类 R2 的 $(1,1,16/3),(1,-1,0),(1,-1,1)$ 可复现假阴性。原抽样索引还遗漏了正轴，导致旧 C9 标准类 250 个目标全为负例。**旧否证和该组统计作废**。问题不在 CLI、Lean 或全矩阵联合 LP 的调用路径。集成修正后使用负号、默认穷举、截断返回未决，正负轴均抽样；[新增回归](../Tests/test_car_vertices.py)独立重跑 4/4 通过。

修订后调用辅助程序的 `main()`，仅把结果写入重定向到内存，C0–C9 全部与[归档结果](../verify_car/results.json)逐节相同。C5 各类 686/686，分别含 40、40、84、60 个正例。C6 四例的 24 点高斯求积和迹／行列式最大相对残差分别低于 `7.1e-16` 和 `1.2e-14`。C9 的 R2 标准类网格对照 250/250（73 正、177 负）；固定 $C=E=0$ 的 R1 只有 28 个标准类正例，不适用同一判据。三个基准点 × 四类的固定方向检查另有 2 格精确见证、10 格穷举排除，与 250 点浮点对照不同。

最后，`Certified.minors` 中的 [fockTrace](../Detmc/Trace.lean#L25-L32) 是主子式和。一般物理 Fock 迹到这一定义的二次量子化桥接、多项 Trotter 误差与连续时间极限、采样效率均未由它证明。第一阶段的[矩条件](../Detmc/Moments.lean#L15-L22)仍是额外假设。联合 LP 是有限方向的非负锥，不是任意同奇偶半正定 Gram 矩阵的完备求解器；浮点无解也不是内核排除证书。
