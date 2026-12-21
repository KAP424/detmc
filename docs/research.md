# 证明地图与复现实验

## 最先看什么

从 [边界参数的生成证书](../examples/Boundary.lean) 开始。`Generated.class0` 给出可行分解，其他三条定理排除对应对称性下任意实数系数 A、B。生成器是候选提议者，不是证明判定者。要核对证书是否对应目标问题，请同时看 `Certified` 的六个参数：类别、U、层间跃迁、三轴交换、A、B。`--check` 不会向 Lean 动态加载外部模型脚本，只渲染精确数值。

```sh
lake build
lake env lean examples/Boundary.lean
lake env lean Audit.lean
```

## 哪些已经由 Lean 证明

| 层次 | 声明 | 结论及关键假设 |
|---|---|---|
| 参数域 | [Cone.exists_iff、isotropic_iff](../Detmc/Cone.lean) | 实数轴系数的六平方线性约束与显式参数域等价，包含边界和零耦合。 |
| 反线性对称性 | [Rung.square、hopping_iff、field_invariant](../Detmc/RungSymmetry.lean) | 四种具体 R 满足 $R\bar R=-I$，层间跃迁条件为充要条件，奇通道乘 i 后保持对称性。 |
| 局域相互作用 | [Fock.rewrite_interaction](../Detmc/Fock.lean) | 在两层四态空间的张量积上直接证明相等；每层 $S_k^2=N/4-D/2$，不忽略诱导的一体项。 |
| 换基去重 | [Fock.representative](../Detmc/Gauge.lean) | 第二层 Pauli 变换在 Fock 空间上的幺正提升，将正例局域交换变为分量绝对值。不是一般动能或所有 HS 表示的等价性分类。 |
| HS 积分 | [Gaussian.hs](../Detmc/Gaussian.lean) | 对有限维厄米 H 和复 z，逐矩阵元证明 $\mathbb E_{x\sim N(0,1)}e^{zxH}=e^{z^2 H^2/2}$；不是数值求积。 |
| 行列式非负 | [kramers_det](../Detmc/Kramers.lean) | 实根的广义特征空间在反线性映射下封闭、复维为偶。消去了原有 `he` 假设，不需要对角化或非零行列式。 |
| 传播 | [weight_nonneg](../Detmc/Propagation.lean) | 同一反线性对称性与每个生成元交换，则对任意有序指数积和实数 $p\ge0$，$p\det(I+\prod_j e^{G_j})$ 为非负实数。 |
| 占据基 | [fockTrace_eq_det](../Detmc/Trace.lean) | 所有占据子集的主子式之和等于 $\det(I+B)$，包括空集。 |
| 模型组装 | [Rung.sign、generator_aux](../Detmc/Bilayer.lean) 和 [Witness.sound](../Detmc/Certificate.lean) | 把上述事实应用到具体通道、单个平方的 Fock 空间 HS 关系和任意有限格点集上的单粒子传播序列。 |

`Audit.lean` 逐条收集关键声明的传递公理依赖，若超出 `propext`、`Classical.choice`、`Quot.sound` 即报错。这是指定声明的依赖审计，不是对 Lean 编译器或整个 mathlib 进行独立重放。根目录早期探索稿 `EvenFinrankWIP.lean` 不属于默认构建；以 `Detmc.lean` 的导入图为准。

## 边界的另一条必要性论证

取标准层交换对称性 $R=\tau_x\otimes i\sigma_y$，令 $C_s$ 是单粒子传播矩阵在成键轨道上下自旋上的压缩。由 [bonding_det](../Detmc/Bonding.lean)，$\det C_s=|a_s|^2+|b_s|^2$，其中 $a_s,b_s$ 是第一行元素。给定有限非负概率混合与 $\mathbb E\operatorname{Re}a_s=1$，不等式 $|a_s|^2+|b_s|^2\ge2\operatorname{Re}a_s-1$ 给出 $\mathbb E\det C_s\ge1$。

[Matches 与 necessary_of_matches](../Detmc/Moments.lean) **另行假定**对每个充分小的正步长，其两粒子矩精确等于

$$f(t)=\tfrac12(e^{-Ut}+e^{3Jt/4}).$$

在这些条件下由 $f(0)=1$ 和右导数非负推出 $4U\le3J$。物理动机：成键轨道双占据态分别在同层双占据与层间自旋单态上有一半权重。**从一般高斯分解推到这些矩条件尚未形式化**；有限精确混合也不可直接等同于六通道的连续场、有限步长 Trotter 模拟。不能据此宣称排除了其他解耦。

## 数值验证与信任边界

[Python 交叉验证](../signfree/oracle.py) 独立按四个模式的反对易关系构造湮灭矩阵，不使用 Lean 的显式自旋矩阵作为输入。在一个 rung 上比较局域重写、逐项 24 点 Gauss–Hermite 积分、随机场路径的 16 维传播积迹与 4 维行列式。默认随机种子 17，16 条路径，每条 4 个时间片，步长 0.125。报告误差为范数除以 `max(1, 参照范数)`。这里没有大 β 所需的 QR/UDV 稳定化，超出容差仅表示数值检查失败，不推翻精确证明。

尚未连接的环节：一般二次量子化的乘法与指数函子性质、物理 Fock 迹到主子式定义的桥接、多个不对易平方项的离散化误差、连续时间极限、采样遍历性和混合时间。逐构型无符号不保证采样高效。搜索结果也不自动说明文献首创性；特别在无层间跃迁时，翻转两条轴常常只是对一层做 π 自旋旋转。

## 如何扩展

1. **扩展等价性去重**：在已证局部 Pauli 旋转之外，把一般层内自旋旋转、层交换、辅助场换号纳入等价类。新代表只有在保持物理动能的等价变换下不可约化时才值得深入查新。
2. **逐项扩展模型**：先加入 $V n_1n_2$，把密度和/差通道的平方与诱导的一体项写成具体 Fock 矩阵，再推导可行域；不要只在输入端多接受一个字段。
3. **走向一般混合通道**：固定对称性，将同奇偶双线性算符的交叉项写成 Gram 矩阵。在 Python 用 SDP 提议，再用有理数或代数数分解证明半正定及 Fierz 重写。求解器超时、浮点不可行和 Lean 排除必须分开报告。
4. **研究其他充分条件**：把 `Invariant` 提升为对指数与乘法封闭的判据接口；新判据必须提供独立的非负性证明。配对型生成元需处理 Pfaffian，不可直接套用保粒子数行列式。

理论背景：[Wu–Zhang 判据](https://arxiv.org/abs/cond-mat/0407272)、[双层模型基准](https://arxiv.org/abs/2408.02031)、[ADSO](https://arxiv.org/abs/2010.01141)、[半群方法](https://arxiv.org/abs/1712.09412)。
