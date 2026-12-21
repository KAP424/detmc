# detmc · 无符号 DQMC 通道搜索与 Lean 核验

> **English overview.** `detmc` searches for sign-free auxiliary-field channels in a bilayer Hubbard model with interlayer XYZ exchange and an optional interlayer density interaction, over four fixed antiunitary symmetry classes. Positive cases provide explicit rational coefficients together with a machine-checked Lean 4 certificate; negative cases rule out the specified ansatz family only. It is not a general sign-problem solver. See [docs/uvj-spec.md](docs/uvj-spec.md) for the formal interface.

研究对象：**双层 Hubbard + 层间 XYZ 交换，可选层间密度作用**。程序对四种固定的反线性对称性分别搜索。省略 `V` 使用六个自旋平方；显式给出 `V`（包括零）使用六个自旋平方和两个密度平方。正例输出具体系数和场类型，负例仅排除所选搜索族内的系数。**这不是通用符号问题求解器，也不把换基得到的通道称为新物理。**

## 运行

在本目录运行。使用 `lean-toolchain` 和 `lake-manifest.json` 固定的 Lean 与 mathlib。新克隆的工程先执行 `lake exe cache get`。精确搜索只需 Python 3.8+ 标准库；数值交叉验证另需 NumPy、SciPy；测试需要 pytest。

```sh
lake build
python -m signfree examples/boundary.json --check --numeric
python -m signfree examples/rotated.json --check --emit-lean Generated.lean
lake env lean Generated.lean
python -m signfree examples/outside.json --check
python -m signfree examples/uvj/density_difference.json --check --numeric
```

`--emit-lean` 只创建新文件。`--check` 把程序生成的封闭命题交给本地 Lean，核对四条定理的公理清单；未指定它时，JSON 中 `lean` 是 `not_run`。`--numeric` 不是形式证明。核验失败返回非零状态；`outside_this_ansatz` 是一个有效的搜索结论，不是程序错误。

### 修改参数

```json
{"U": "5/4", "J": [3, -2, -1], "t_perp": 0}
```

`U`、`J` 必填，`J` 是各向同性标量或按 x、y、z 排列的三个数。`t_perp` 可省略（默认 0），`V` 为可选的层间密度耦合。支持整数、十进制数与分数字符串，不经二进制浮点判定边界。未知字段会报错。程序为每种可行对称性构造**一个**代表解，不列举同一对称性下的连续解族。

| 示例 | 预期值 | 用途 |
| --- | --- | --- |
| [boundary](examples/boundary.json) | `c=0`, A=(0,0,0), B=(2,2,2) | U=3，J=4，恰在边界 |
| [outside](examples/outside.json) | 全部排除 | 同一 U，J=3.99，在边界外 |
| [rotated](examples/rotated.json) | `c=1` | 各向异性、实场与虚场混合 |
| [blocked](examples/blocked.json) | 全部排除 | 对上一例打开层间实跃迁 |
| [zero](examples/zero.json) | 全部可行 | 零相互作用，不除以零 |

## 第二阶段：U–V–XYZ 八平方族（显式 V）

输入 JSON 里**显式给出 `V`（含 0）**即切换到第二阶段：在六个自旋平方之外加入密度平方 $-C N^2 + E L^2$（$N=n_1+n_2$ 和配实场，$L=n_1-n_2$ 差配虚场，系数为零各自关闭）。冻结接口见 [docs/uvj-spec.md](docs/uvj-spec.md)。省略 `V` 时一切保持第一版行为，输出 `ansatz` 为 `rung-spin-squares-v1`；显式 `V` 的报告为 `rung-spin-density-squares-v2`。可行域是

$$(c=0\ \lor\ t_\perp=0),\qquad d_k J_k\ge0\quad(\forall k),\qquad V\le0,\qquad 4|U|\le \sum_k d_kJ_k-4V .$$

确定性见证把 $U$ 投影到闭区间 $[V,-V]$：$q=\max(V,\min(U,-V))$，$C=\frac{-V-q}4$，$E=\frac{-V+q}4$，一体修正 $\lambda=\frac U2-q=\frac U2+2(C-E)$（**不是** $U/2$，也不得把 $U_s/2$ 加两次）。$J=0$ 时恰为 $V\le-|U|$；任意大的反铁磁交换也不能在这八个平方内抵消排斥 $V>0$ 的符号障碍。$V=0$ 强制 $C=E=0$，可行域与偏置完全退回六平方——零切片没有扩区。

v2 正类行新增 `C,E,number_shift,density_sum_field,density_difference_field`，负行列出违反的动能、逐轴、$V$ 或预算条件；根级 `number_shift` 与 `representative_J` 仅有解时输出。`--emit-lean` 生成的每个正例除 `Certified` 外还断言 `numberShift U C E = <精确分数字面量>`，把该字面量改错会被 Lean 拒绝；无解模型生成经 `witness_iff` 反向的 `¬ ∃ A B C E` 排除命题。`--numeric` 对正类行调用 [signfree/uvj_oracle.py](signfree/uvj_oracle.py)（独立 CAR 构造），不是形式证明。

| 示例 | 预期值 | 用途 |
| --- | --- | --- |
| [uvj/density_difference](examples/uvj/density_difference.json) | 四类全正，C=0, E=1/2, λ=−1/2 | $U=1,V=-1,J=0$：只开密度差平方，见 [DensityDifference.lean](examples/uvj/DensityDifference.lean) |
| [uvj/rotated_density](examples/uvj/rotated_density.json) | `c=1` 正，其余排除 | 异号轴 + 密度通道，见 [RotatedDensity.lean](examples/uvj/RotatedDensity.lean) |
| [uvj/density_boundary](examples/uvj/density_boundary.json) | `c=0` 正 | $4U=\sum dJ-4V$ 预算边界 |
| [uvj/repulsive_density](examples/uvj/repulsive_density.json) | 全部排除 | $V=1>0$，预算再大也无解 |
| [uvj/zero_axis](examples/uvj/zero_axis.json) | `c=0,1` | 零轴不强制唯一类别 |

核验链：[参数域与确定性构造](Detmc/UVJCone.lean) → [密度平方、场奇偶性与格点提升](Detmc/UVJOperators.lean) → [语义证书](Detmc/UVJCertificate.lean) → [公理白名单审计](Audit.lean)。[文献对照](docs/uvj-literature.md)解释了为什么部分正 `V` 模型可以在八平方族之外无符号。

### 研究扩展：层间键与电流（不改变 CLI 判据）

固定 `c=0`，令 $s=J_x+J_y+J_z$、$m=\min_i J_i$、$b=\max(0,V,-m/4)$。在八平方之外允许一组单态和三组三重态键／电流等权平方对。对[所定义的耦合常数变换](Detmc/UVJRayCone.lean#L47-L72)，Lean 已证明其[可行域充要条件](Detmc/UVJRayCone.lean#L212-L268)：

$$m\ge4V,\qquad J_i+J_j\ge0\ (i\ne j),\qquad 4|U|\le s-4V-8b.$$

例如 $U=1,V=-1,J=(-8/3,16/3,16/3),t_\perp=1/2$ 时，四类八平方都不可行。取三重态 x 轴权重 $r_x=2/3$，其余权重取零，剩余参数变成 $V'=-1/3,J'=(0,8/3,8/3)$，落回八平方可行域。这里的结论是[参数层的严格分离](Detmc/UVJRayCone.lean#L278-L314)；额外平方对的费米算符恒等式用独立的 16 态矩阵核对，尚未接入 Lean 物理证书。它不等同于一般 Gram 分类或文献首创。独立重放：

```sh
lake build Detmc.UVJRayCone
python experiments/uvj_gram.py
```

## 约定及可行域

一个 rung 上有两个自旋 1/2 轨道，取 $S_{\ell k}=c_\ell^\dagger\sigma_k c_\ell/2$、$D_\ell=n_{\ell\uparrow}n_{\ell\downarrow}$。相互作用使用**未平移**的 Hubbard 项。$N$ 是两层总粒子数。

$$H_{\rm int}=U(D_1+D_2)+\sum_{k=x,y,z}J_k S_{1k}S_{2k}.$$

搜索以下恒等分解（A、B 都是**带符号**系数）：

$$H_{\rm int}=\frac U2 N+\sum_k [A_k(S_{1k}+S_{2k})^2-B_k(S_{1k}-S_{2k})^2].$$

层内动能取实、两层相同、自旋无关；可含任意公共化学势。另允许层间实跃迁 $-t_\perp\tau_x\otimes I$。模式顺序是第一层上下自旋、第二层上下自旋。对称性为 $R\mathcal K$，其中 $\mathcal K$ 逐元素复共轭。`d` 是自旋差的奇偶性，自旋和的奇偶性相反。

| c | R（层 ⊗ 自旋） | d | 本搜索允许的层间跃迁 |
|---|---|---|---|
| 0 | $\tau_x\otimes i\sigma_y$ | +++ | 任意实数 |
| 1 | $i\tau_y\otimes\sigma_z$ | +−− | 0 |
| 2 | $i\tau_y\otimes I$ | −+− | 0 |
| 3 | $i\tau_y\otimes\sigma_x$ | −−+ | 0 |

对每种允许的对称性，要求 $2(A_k+B_k)=J_k$、$\sum_k(B_k-A_k)=2U$、$d_k A_k,d_k B_k\ge0$。这组条件的**充要参数域**是

$$d_k J_k\ge0\quad(\forall k),\qquad 4|U|\le S:=\sum_k d_k J_k.$$

构造：$r=4U/S$（S=0 时取 0），$A_k=(1-rd_k)J_k/4$，$B_k=(1+rd_k)J_k/4$。在 c=0、各向同性且 $U\ge0$ 时，化为 $3J\ge4U$。这个边界针对所列平方分解，不等于所有粒子空穴、Majorana 或非局域方法的极限。

正例额外输出 `representative_J`：在所列局域自旋换基下，交换耦合归一到绝对值。例如 `(3,-2,-1)` 在第二层绕 x 轴旋转 π 后对应 `(3,2,1)`。这是局部相互作用的[幺正等价证明](Detmc/Gauge.lean)，不能据此忽略动能条件。

对每个平方 $gO^2$（注意 $g=A_k$ 或 $-B_k$），取标准正态实变量 $x$，令 $z^2/2=-\Delta\tau g$，使用 $\exp(zxO)$。$g>0$ 取纯虚 $z$，$g<0$ 取实 $z$。不同平方项一般不对易：**单项 HS 恒等式不等于整个相互作用的有限步长精确分解**。物理模拟仍需指定 Trotter 顺序并控制步长误差。

## 核验与后续

- [证明路线、范围和扩展接口](docs/research.md)
- [精确求解器](signfree/search.py) 和 [Lean 证书生成器](signfree/certificate.py)
- [U–V–XYZ 冻结接口](docs/uvj-spec.md)、[v2 搜索](signfree/uvj.py)、[v2 证书生成器](signfree/uvj_certificate.py) 与 [独立数值核验](signfree/uvj_oracle.py)
- [通道参数域](Detmc/Cone.lean)、[Kramers 证明](Detmc/Kramers.lean)、[任意长度有序传播积](Detmc/Propagation.lean)

```powershell
python -m pytest -q
lake env lean Tests/Kramers.lean
lake env lean Audit.lean
$env:DETMC_LEAN='1'; python -m pytest -q
```

最后一行启用较慢的实际 Lean 回归测试，包括被篡改的系数和错误的不存在性断言。POSIX shell 使用 `DETMC_LEAN=1 python -m pytest -q`。

## 参与贡献

参见 [CONTRIBUTING.md](CONTRIBUTING.md)。问题反馈和 PR 都欢迎；提交前请先在本地跑通 CI 中对应的检查。项目采用 [Apache License 2.0](LICENSE)。
