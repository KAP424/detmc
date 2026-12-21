# uvj-prior-art：双层 U–V–XYZ 无符号区域的可计算文献基准（t3）

日期：2026-12-21。检索截止：2026-12-21（arXiv / Semantic Scholar / 定向原文抓取）。
本文件只做文献基准，不修改旧报告；与 [uvj-literature.md](uvj-literature.md)、[uvj-spec.md](uvj-spec.md)、[uvj-gram.md](uvj-gram.md)、[uvj-psd.md](uvj-psd.md) 的分工：那四份记录项目内部推导与验收，本文件把"文献已经给了什么、还差什么"做成可逐条判定的清单。手算与换算均非 Lean 证明。

**四层标记**（全文适用）：

- 【原文】= 原文正文直接印出的结论（给出版本、公式号/页码、永久链接）。
- 【原文条件】= 原文印出的充分条件（耦合符号/矩阵条件），区域闭式未印出。
- 【换算】= 由【原文】或【原文条件】经一行~数行代数换到本项目约定的结果；给出推导要点，可独立复核。它不是原文陈述，也不是新机制。
- 【本次推导】= 本文件新做的推导。【未查明】= 本次检索未定位或未逐节核对。

## 0. 统一约定

沿用 [uvj-spec.md](uvj-spec.md) §模型与 [uvj-literature.md](uvj-literature.md) §1：自旋 $S_{\ell k}=c_\ell^\dagger\sigma_kc_\ell/2$（密度不带 1/2），未平移目标 $H_{\rm int}=UD+VM+\sum_kJ_kS_{1k}S_{2k}$，$N=n_1+n_2$，$L=n_1-n_2$，$D=\sum_\ell n_{\ell↑}n_{\ell↓}$，$M=n_1n_2$，$\Sigma_k=S_{1k}+S_{2k}$，$\Delta_k=S_{1k}-S_{2k}$，$Q_x=F+F^\dagger$，$Q_y=-i(F-F^\dagger)$，$F=\sum_\sigma c_{1\sigma}^\dagger c_{2\sigma}$，$Q_{xk},Q_{yk}$ 为其自旋版。

**化学势映射**【换算，引 uvj-literature §1】：文献相互作用多为 $U(n_{\ell↑}-\tfrac12)(n_{\ell↓}-\tfrac12)+V(n_1-1)(n_2-1)$，等于 $UD+VM-(\tfrac U2+V)N+(\tfrac U2+V)$；若文献另写 $-\mu N$，则 $\mu_{\rm here}=\mu_{\rm paper}+U/2+V$ 并另计常数。**自旋若按 $c^\dagger\sigma c$ 定义，交换系数差 4 倍**。填充与 $t_\perp$：无符号结论逐条标注其对半填充、二分格、$t_\perp\neq0$ 的依赖；凡依赖粒子–空穴变换的结论（Huang 2018、Golor–Wessel 2015）不能移到任意共同化学势。

**WZ 归一化裁决**【本次推导，依据原文自例】：[Wu–Zhang, PRB **71**, 155115 (2005)](https://arxiv.org/abs/cond-mat/0407272)（arXiv v3；ar5iv 全文：§V 式 (60)–(69)；期刊版 p.155115-9/10 已由 [uvj-literature.md](uvj-literature.md) §2 核对）的 (66)、(69) 印刷系数与 (65) 的算符归一化互相矛盾。用原文自己的两个数值例裁决：

1. 负 U 双层例（原文 T2 段后）："setting $g_c=-g_{t1}/4=-U/2\ge0$"、其余为零。把 (68) 各项按 (64)(65) 的算符直接展开，$U_{\rm paper}=-g_c+g_{t1}/4=U,\ V_{\rm paper}=-g_c-g_{t1}/4=0,\ J=0$ 恰好成立；按 (69) 印刷的 $U=-4g_c+g_{t1}$ 读则得 $4U\neq U$。
2. Capponi–Wu–Zhang 的半填充例 $(U,V,J)=(0,\tfrac12,2)$（WZ §V 引 [10]）：展开 (65) 得 $g_{v1}=\tfrac{3J}4-U+V=2,\ g_{v2}=\tfrac J4+U-V=0,\ g_c=0$，代回 $V=g_{v1}/4=\tfrac12,\ J=g_{v1}=2$ 成立；按 (66) 印刷的 $4g_{v1}$ 读则 $g_{v1}=\tfrac12$，代回只得 $V=\tfrac18$。

结论：自洽映射为 $U=-g_c+\tfrac34 g_{v2}\cdot\mathbf{1}+\tfrac14 g_{t1}-\tfrac34 g_{t2}\cdot\mathbf{1}$、$V=-g_c+\tfrac14g_{v1}-\tfrac14g_{t1}-\tfrac34g_{t3}$、$J_k=g_{v1}+g_{v2}+g_{t2}+g_{t3}$（各向同性切片；逐轴推广把 $g_{v2},g_{t2}$ 换成 $g_{v2k},g_{t2k}$）；(66) 印刷式对 $g_{v1},g_{v2}$、(69) 印刷式对全部耦合多乘 4（$g_{t3}$ 为 2）。**区域形状对每耦合的正数重标不变**（见 §2.2、§2.3 的射线形式），故下文区域结论不受此歧义影响；仅"具体见证系数"必须按本节映射。该裁决与 [uvj-literature.md](uvj-literature.md) §2 的"归一化疑点"一致并把它升级为有原文内证的重标结论。**定位告诫**：这是本项目基于原文内证的重标推断，**不是** WZ 作者或期刊的公认勘误；不排除原文另有自洽约定（如其 $g_t$ 场算符定义与 (64) 不同），本文件只固定本项目使用的映射。

## 1. 第一层：【原文】/【原文条件】直接公布

### 1.1 Wu–Zhang 2005（主对照文献；追引 (67)(68)(69) 的根）

出处：C. Wu, S.-C. Zhang, PRB **71**, 155115 (2005)；arXiv:cond-mat/0407272（v3）；[ar5iv 全文](https://ar5iv.labs.arxiv.org/html/cond-mat/0407272)；[期刊 PDF（Westlake 镜像）](https://wucj.lab.westlake.edu.cn/publication/PRB155115_2005.pdf)。以下 EQ 号为 ar5iv/arXiv v3 编号。

- 【原文】§III 基本定理框架：(36) 16 个粒子–空穴双线性 $n,n_a,L_{ab}$；(38) **Fierz 恒等式** $\sum_{ab}L_{ab}^2+\sum_a n_a^2+\tfrac54(n-2)^2=5$；(39) $T=RC$ 下 $n,n_a$ 偶、$L_{ab}$ 奇。这是"Gram/Fierz"方向在原文中的落点：平方族受一条 Fierz 线性关系约束。
- 【原文】§V (60)：SZH 双层模型（$t_\parallel$ 层内、$t_\perp$ 层间、共同 $\mu$、$U(n-\tfrac12)(n-\tfrac12)$、$V(n_c-1)(n_d-1)$、$J\vec S_c\cdot\vec S_d$）。(61) $J=4(U+V),\mu=0$ 与 (62) $J=4(U-V),t_\perp=0$ 是两条 **SO(5) 模型对称线**（pp/ph 通道），不是无符号假设；[uvj-literature.md](uvj-literature.md) 已注明 (67) 不以它们为前提。
- 【原文】(63)：$T_1=(\text{层交换})\,T_2$，$T_2$ 为通常自旋时间反演（不换层）。(64)：16 双线性的奇偶表——**$T_1$ 下 $n,n_1,\dots,n_5$ 偶、其余（$\mathrm{Re}\pi,\mathrm{Im}\pi,\vec S,Q$）奇；$T_2$ 下 $n,n_5,\mathrm{Im}\pi,Q$ 偶、其余（$n_1,n_{2,3,4},\mathrm{Re}\pi,\vec S$）奇**。本项目 `T0=(τx⊗iσy)K` 与 $T_1$ 至多差相位；$T_2$ 对应"普通 TR"，**不在项目四类 $c=0..3$ 之内（四类均交换层投影）**。
- 【原文】(65)+(66)+(67)：$g_c,g_{v1},g_{v2}\ge0$ 时 $T_1$ 不变分解无符号，区域
  $$\text{(67)}:\quad \tfrac34J+V\ge U\ge-\tfrac14J+V,\qquad \tfrac34J\ge U+3V .$$
  等价三条件 $g_c\ge0\iff U+3V\le\tfrac34J$、$g_{v1}\ge0\iff U\le V+\tfrac34J$、$g_{v2}\ge0\iff U\ge V-\tfrac14J$【换算，(66) 反解；$J\ge0$ 自动】。适用于**任意填充、任意晶格、实 $t_\perp$**（原文明确"regardless the doping and lattice topology"）。半填充实例 $(0,\tfrac12,2)$，$t_\parallel=1,t_\perp=0.1$（原文引用 [10]）。
- 【原文条件】(68)+(69) + 正文段："For any given values for $U,V,J$, if we can find a set of $g_c,g_{v1},g_{v2},g_{t1},g_{t2},g_{t3}\ge0$, then we can perform the HS transformation keeping the invariance under the $T_1$ operation… This general decoupling scheme extends the valid parameter region in Eq. (67)." 即 **T1 六耦合全非负**为原文印出的充分条件（(68) 的六组方向 = [uvj-literature.md](uvj-literature.md) §2 表的 $g,h,b,x,a,y$ 六射线）。
- 【原文条件】**T2 段**（(69) 之后）："we can also consider to perform HS decoupling with the invariance under the usual definition of the time reversal operation $T_2$. After setting $g_{v1},g_{t3}=0$, we have the condition that $g_c\ge0,\ g_{v2}\le0,\ g_{t1}\le0,\ g_{t2}\ge0$."（随后一句"based $T_1$ also enlarges…"按上下文应读作 $T_2$，疑印刷笔误。）**T2 锥条件为原文印出；其 $(U,V,J)$ 闭式原文未印**（见 §2.2【换算】）。
- 【原文】负 U 双层例：$(U<0,V=J=0)$ 在 (67) 外，但取 $g_c=-g_{t1}/4=-U/2$（T2 方案）无符号。
- 【原文】§VI (70)–(73)：**单层键相互作用**模型，$g_{sbd},g_{scur},g_{tbd},g_{tcur}\ge0$ 时无符号；换算到 $V$（近邻电荷）、$J_s$（Heisenberg）可正可负、$J_c$（对 hopping）必须非负【换算，原文 (71) 已给映射】。这是键/电流通道的原文公布区，但对象是**单层格点间**相互作用，不是 rung 的 $M=n_1n_2$。

### 1.2 Capponi–Wu–Zhang 2004

S. Capponi, C. Wu, S.-C. Zhang, "Current carrying ground state in a bilayer model of strongly correlated systems", PRB **70**, 220505(R) (2004)；arXiv:[cond-mat/0403585](https://arxiv.org/abs/cond-mat/0403585)；DOI [10.1103/PhysRevB.70.220505](https://doi.org/10.1103/PhysRevB.70.220505)；[PDF（Westlake 镜像）](https://wucj.lab.westlake.edu.cn/publication/PRB220505.pdf)。【原文，经 uvj-literature §3 核对 (1)(6) 图 3】首次把 (67)-型 $T_1$ 通道用于双层模型并证明层间电流基态；其参数区为 (67) 的一个切片（含 $U,V,J$ 同正部分）。**正 $V$ 有文献先例，任何"排斥 $V$ 首次无符号"的声明均不成立。**

### 1.3 判据级统一框架（Kramers / Majorana / 半群 / split orthogonal）

- 【原文条件】Z.-C. Wei, C. Wu, Y. Li, S. Zhang, T. Xiang, "Majorana positivity and the fermion sign problem…", PRL **116**, 250601 (2016)；arXiv:[1601.01994](https://arxiv.org/abs/1601.01994)。摘要级已核：证明 **Majorana reflection positivity** 与 **Majorana Kramers positivity** 两个充分条件，统一此前 AFQMC 已知无符号格点费米子模型，并给出无粒子–空穴对称的排斥模型、带自旋翻转的拓扑绝缘体等新例。**逐条定理号与条件矩阵式未转录**（见 §4 查新 1）。
- 【原文条件】Z.-C. Wei, "Semigroup approach to the sign problem in quantum Monte Carlo simulations", PRB **110**, 075146 (2024)；arXiv:[1712.09412](https://arxiv.org/abs/1712.09412)（v3 2024-08；即 [research.md](research.md) §理论背景的"半群方法"）。ar5iv 全文已核（§III–V）：权 $p=\det(I+e^{A_1}\cdots e^{A_k})^{1/2}$（Majorana 基，$A_i$ 复斜对称）；主结果为两条实正交反对合条件
  $$\text{(2)}\quad J_1^TAJ_1=\bar A,\qquad \text{(3)}\quad i(J_2A-\bar AJ_2)\le0,$$
  $J_1,J_2$ 实正交、$\{J_1,J_2\}=0$，$J_1^2=\pm I$ 分别对应 $T^2=\pm1$，$J_2$ 斜对称（$iJ_2$ 为不定度量 $\eta$）。Table I 分 (a)–(f)：等号情形回覆对称性判据（Kramers、split orthogonal、Majorana）；**不等号（收缩）情形给出超出纯对称性的新无符号类**；(e)（$J_1$ 对称）恰为 Majorana reflection positivity，(f)（$J_1$ 斜对称）为新类。原文声明其框架涵盖"所有已知基于半群的无符号模型"。**这就是不定度量 $\eta$-收缩判据的一般形式**（见 §2.4）。
  补充（t6 全文已核；式号按 arXiv v3 HTML，ar5iv 版编号不同）：§V(f) 给其自带例子 $H=H_0+H_\perp+H_p+H_U$（**v3 HTML 式 (15)–(18)；ar5iv 版编号 (7)–(10)）**：**两组分（$c,d$）方格模型**——层内 $t$（$H_0$，式 (15)）+ 交错 x 磁场型组分间耦合 $H_\perp=-t_\perp\sum_i(-1)^{x_i+y_i}(c_i^\dagger d_i+\mathrm{h.c.})$（式 (16)）+ $d$ 波配对 $\Delta$（式 (17)）+ 组分间 Hubbard $U\ge0\,(c^\dagger c-\tfrac12)(d^\dagger d-\tfrac12)$（式 (18)），经粒子–空穴变换无符号，$t_\perp\neq0$ 时原文注明有单粒子隙。**它是同格点两组分方格例，不是本项目实跃迁双层 UVJ**（$c,d$ 非两个空间层；含配对）；机制走 p–h 而非 η-收缩。§V 另给迹不等式 $\mathrm{tr}(h'_1\cdots h'_m g_0)\ge0$（**v3 HTML 式 (19)；ar5iv 版 (11)**；$h'_s$ 属不变锥）——算符层正性命题；strict reflection positivity 可证有限系统基态唯一（引其 [39,40]）；§V 还有"多层系统逐块判据组合"的展望段——机制级先声，非模型级参数化。
- 【原文条件】L. Wang, Y.-H. Liu, M. Iazzi, M. Troyer, G. Harcos, "Split orthogonal group: A guiding principle for sign-problem-free fermionic simulations", PRL **115**, 250601 (2015)，DOI [10.1103/PhysRevLett.115.250601](https://doi.org/10.1103/PhysRevLett.115.250601)；arXiv:[1506.05349](https://arxiv.org/abs/1506.05349)（期刊号据 arXiv abs 页 Journal reference 字段核对；2026-12-21 早版曾误写 PRB 93, 205108，经 frontier 指出后更正）。split orthogonal 群元素的行列式不等式给无符号判据；统一 CTQMC 与 Majorana 表示的部分结果；对象为二分格。Wei 2024 把它列为 (2)+(3) 等号情形的特例。
- M. Troyer, U.-J. Wiese, "Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations", PRL **94**, 170201 (2005)；arXiv:[cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370)，DOI [10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201)。abs 页已核（2026-12-21）：**第二作者是 Uwe-Jens Wiese**，与 Golor–Wessel 2015 的 Stefan Wessel 是不同学者，勿混引；摘要级已核：sign problem NP-hard ⟹ 通用多项时解几乎不可能；逐字定理未核。

### 1.4 双层/扩展模型的具体公布区（2024–2026 与更早）

以下每条的系数换算已在 [uvj-literature.md](uvj-literature.md) §4 完成并复核的标"已换算"；本文件只补出处与限定条件。

| 文献 | 模型与条件 | 公布区（原约定） | 标记 |
|---|---|---|---|
| [arXiv:2408.02031](https://arxiv.org/abs/2408.02031) = Ma–Ma–Wu, Chin. Phys. Lett. **42**, 110705 (2025)（arXiv 仅 v1，作者 Ma–Ma–Wu；CPL 刊出版作者为 Ma、Fan、Ma、Wu，[uvj-literature.md](uvj-literature.md) §4 引刊出版 PDF，两版差异未逐页核对） | 有限温 DQMC 双层；共同 μ、实 $t_\perp$；五 Γ 解耦 | $g_0=g_4=g_5=0$、前三等权切片 $V=0,\ J=4U/3$ | 已换算 |
| [arXiv:2510.24405](https://arxiv.org/abs/2510.24405)（Front. Phys. 2026, 115202） | 双层扩展 Hubbard XXZ 投影 QMC；无显式 $t_\perp$ | $g=\tfrac s{16}-\tfrac U4-\tfrac{3V}4,\ h=\tfrac s{16}-\tfrac U4+\tfrac V4,\ g_k=\tfrac{J_k}4-h$，$s=2J_\perp+J_z$；强调 $U\le s/4$（仅上界，不替代各 $g_k\ge0$） | 已换算 |
| [arXiv:2510.19313v2](https://arxiv.org/abs/2510.19313) | 投影 QMC；$U=0$、含层间排斥与空穴掺杂；$J_\perp$ 三轴同强 | $-\tfrac{3J_\perp}4\le V\le\tfrac{J_\perp}4$（$t_\parallel=1,t_\perp=0.1,J_\perp=2$） | 已换算 |
| [arXiv:2601.13108v1](https://arxiv.org/abs/2601.13108) | $V=t_\perp=0$、一般填充 | $|U|<\tfrac34J$ | 已换算 |
| [arXiv:2611.10039v1](https://arxiv.org/abs/2611.10039)（Rayudu 等） | 四模式 $-\tfrac g2N(N-1)$ = $(U,V,J)=(-g,-g,0)$；Kramers 对称下高效模拟的算法边界 | 附录 D (78)–(79)：有 $T$ 不变分解类 ⊃ 高效算法适用类 | 已换算 |
| [arXiv:1809.06439](https://arxiv.org/abs/1809.06439)（PRL 124, 077601） | 二分格、$J=t_\perp=0$、两层等量反向掺杂（第二层 p–h 变换） | $|U|\le V_{\rm paper}$ ↔ 本项目 $|U|\le-V_{\rm here}$；**依赖 p–h 变换，非任意共同 μ** | 已换算 |
| [Golor–Wessel, PRB 92, 195154 (2015)](https://arxiv.org/abs/1509.02367)（M. Golor, **S. Wessel**；与 Troyer–Wiese 的 U.-J. Wiese 不同人） | 半填充、二分格、$J=0$、允许 $t_\perp$ | $0\le V_\perp\le U$（粒子–空穴 + 自旋行列式配对法，非 Kramers 通道） | 已换算 |
| [arXiv:2207.11555](https://arxiv.org/abs/2207.11555)（Yao–Wang–Wang, PRB 106, 195121） | **单层**方格 Hubbard + 最近邻密度相互作用 $V$，半填充 | $|U|\ge4|V|$（键上离散 HS 场） | 本次新增 |
| [arXiv:2304.13083v2](https://arxiv.org/abs/2304.13083)（Caplan–Orgad） | 单轴 $-U_p\Sigma_z^2$ | 换算为 $(U,V,J_z)=(U_p/2,0,-2U_p)+\lambda N$；$t_\perp=0$ 时是反铁磁单轴边界的换基 | 已换算 |
| [arXiv:2512.09025](https://arxiv.org/abs/2512.09025)（Xu Zhang, PRB 114, L231102 (2026)） | 双层镍酸盐两轨道模型；"certain values of interaction parameters"下 Kramers 反线性对称 | 未给 $(U,V,J)$ 型区域；用的是 **Kramers（$T^2=-1$ 型）**而非 $\eta$-收缩 | 本次新增 |
| Wei 2024 §V(b) | spinless 二分格半填充（fermion bag / split orthogonal / Majorana） | 判据级应用，无 UVJ 参数 | 本次新增 |

相邻但无区域声明的引用方向（WZ 引文全表中筛出）：[arXiv:2609.23942](https://arxiv.org/abs/2609.23942)（Lee–Yang 定理 for fermions，v2 2026-11：吸引 Hubbard、二分排斥 Hubbard、Hofstadter 的零点自由 ⟹ 高效算法；**与 (67)/T2/收缩区域的交集未逐节核对**）；[arXiv:2609.01724](https://arxiv.org/abs/2609.01724)（反线性对称 FGS 的双线性关联，2026-09；框架相邻）；[arXiv:1806.05405](https://arxiv.org/abs/1806.05405)（两局域 qubit 哈密顿量何时 stoquastic，Quantum 2019；严格分类，对象不同）；[arXiv:1411.7383](https://arxiv.org/abs/1411.7383)、[arXiv:1206.0742](https://arxiv.org/abs/1206.0742)（Majorana QMC/无符号金属反铁磁）；[arXiv:2203.04070](https://arxiv.org/abs/2203.04070) 及参数化配分函数系列（2208.13777、2211.12480、2212.00580、2412.01384）声明"通用解"——与逐构型无符号及采样效率的关系未核实，**不作为区域来源**。

## 2. 第二层：【换算】可由原文方向直接推出的区域

### 2.1 T1 六射线闭包（同锥非负组合）

【原文条件】= §1.1 的"六耦合全非负"段；【换算】= 射线方向表（[uvj-literature.md](uvj-literature.md) §2，本项目重算并经 §1.1 归一化裁决校核）：

| 耦合 | 射线方向 $(U,V,J)$（逐轴化） | 奇偶（T1） |
|---|---|---|
| $g_c\ge0$ | $(-1,-1,0)$ | $n$ 偶 |
| $g_{v1}\ge0$ | $(0,1,4)$（三轴同加） | $n_1,n_5$ 偶 |
| $g_{v2k}\ge0$ | $(1,0,4)_k$（逐轴） | $\Delta_k$ 偶 |
| $g_{t1}\ge0$ | $(1,-1,0)$ | $Q$ 奇 |
| $g_{t2k}\ge0$ | $(-1,0,4)_k$（逐轴） | $\Sigma_k$ 奇 |
| $g_{t3k}\ge0$ | 逐轴 $(0,-1,\ J_k=-4,\ J_{i\neq k}=+4)$；三轴等权和 $\sum_k$ 才是 $(0,-3,4,4,4)$（跨轴耦合：每轴电流对平方含其余两轴 $+4$） | $\mathrm{Re}\pi,\mathrm{Im}\pi$ 奇 |

**原文与推广的区分**：原文 (68) 中 $g_{v1},g_{v2},g_{t2},g_{t3}$ 均为单一耦合（三轴同权）；上表的 $g_{v2k},g_{t2k},g_{t3k}$ 逐轴化是**本项目推广**（T1 奇偶逐轴成立，故逐轴场合法，但原文未印）。

**与 RayCond 的对应**【换算】：六个射线族（逐轴版）逐一代入 [uvj-psd.md](uvj-psd.md) 的 RayCond（$4V\le J_i$、$J_i+J_j\ge0$、$4|U|\le s-4V$、$4|U|\le s-12V$、$4|U|\le s-4V+2J_i$）全部通过（多数取等；例 $g_{t3k}$ 射线使 $4V=-4=J_k$ 取等）。故 **T1 六射线闭包 ⊆ RayCond 区域**，与 class-0 Gram 上界一致：RayCond 外不可能有 T1 见证；RayCond 内可能仍有六射线外的点（上界不必紧）。

各向同性闭包（[uvj-literature.md](uvj-literature.md) §3 消元）【换算】：
$$J\ge0,\qquad |U|\le\tfrac34J-V-2\max(0,V).$$
(67) 是其中 $x=a=y=0$ 的三射线子锥。**注意 $y$ 射线耦合三轴**，各向异性闭包没有逐轴独立公式；各向异性成员判定用 §3.3 的谓词序列。

### 2.2 T2 锥（普通 TR；本轮 t3 主要新换算）

【原文条件】= §1.1 T2 段；【换算】（本文件推导，两处原文自例校核）：T2 奇偶（(64)）给出 $g_{v1}=g_{t3}=0$、$g_c\ge0$、$g_{v2k}\le0$、$g_{t1}\le0$、$g_{t2k}\ge0$，射线方向
$$(-1,-1,0),\quad (-1,0,-4)_k,\quad (-1,+1,0),\quad (-1,0,+4)_k$$
（逐轴版把中间两条换成逐轴射线）。设 $(U,V,J)=\sum w_i\,\mathrm{ray}_i,\ w_i\ge0$，则 $-U=(w_c+w_{t1})+3(w_{v2}+w_{t2})\cdot\mathbf 1\ge|w_{t1}-w_c|+3|w_{t2}-w_{v2}|\cdot\mathbf 1\ge|V|+\tfrac34|J|$（各向同性）；反向可达（取 $w_c=\max(-V,0)$ 等显式分解）。故

$$\boxed{\text{T2 区域（各向同性）}: \; U\le-|V|-\tfrac34|J|;\qquad \text{逐轴推广}: \; U\le-|V|-\tfrac14\sum_k|J_k|.}$$

对每耦合正数重标不变（§0 裁决），且与两组独立检查一致：WZ 负 U 例（$g_c=-U/2,g_{t1}=2U$，两权重非零同号）是 T2 锥的**内点**（$-U=|U|>|V|+\tfrac14\sum_k|J_k|=0$ 严格；其 $J=0$ 是切片而非边界）；frontier/t4 的种子 $2(\Sigma_j^2+\Delta_k^2)-N\leftrightarrow(U,V,J)=(-2,0,(4,-4,0))$ 满足 $-2=-\tfrac14(4+4)$ 恰在逐轴边界。**分类**：条件【原文条件】；闭式【本次推导】。该锥不含于 T1 六射线闭包：$(-1,0,-4)_k$ **不是** $(-1,0,4)_k$ 的反向，而是 T1 射线 $(1,0,4)_k$（$g_{v2k}\ge0$）的反向；$(-1,+1,0)$ 是 $(1,-1,0)$（$g_{t1}\ge0$）的反向；T2 锥内的 $(-1,0,4)_k$ 与 T1 射线 $g_{t2k}\ge0$ 同向（两锥共享该射线），也**不属于项目四类 $c=0..3$（均换层）**；$t_\perp\neq0$ 允许（$\tau_x\otimes I$ 为 T2 偶）。

### 2.3 并集与重叠（可复核比较方法）

成员判定谓词（按成本排序，任一通过即"已知"）：

1. **八平方并集**（4 类，[uvj-spec.md](uvj-spec.md)）：$(c=0\lor t_\perp=0)\ \land\ d_kJ_k\ge0\ \land\ V\le0\ \land\ 4|U|\le s-4V$，$s=\sum d_kJ_k$。
2. **class-0 Gram 射线区域** RayCond（[uvj-psd.md](uvj-psd.md)，Lean 已证上界）：$4V\le J_i\ \forall i$；$J_i+J_j\ge0$；$4|U|\le s-4V$；$4|U|\le s-12V$；$4|U|\le s-4V+2J_i\ \forall i$。
3. **T1 六射线闭包**（§2.1；各向同性用闭式，各向异性逐轴解射线 LP）。
4. **T2 锥**（§2.2）：$U\le-|V|-\tfrac14\sum_k|J_k|$。
5. **(67) 三射线子锥**（§1.1）。
6. 文献切片（§1.4 表）逐条参数比对。

解析关系【换算】：T1 锥 ∩ T2 锥共享射线 $(-1,-1,0)$（$g_c$）与 $(-1,0,4)_k$（$g_{t2k}$；三轴等权和为 $(-3,0,4)$）；T2 独有射线是两条反向轴射线（$(-1,0,-4)_k$ 与 $(-1,+1,0)$）；两锥的并严格大于任一锥。**并集外的点才是查新候选**；例：$(\tfrac14,1,(2,1,4))$（frontier/t4）不在八平方并集（$V>0$）、不在 RayCond（$4V\le J_y=1$ 破）、不在 T2 锥、各向异性使 §2.1 闭式不适用——属 §2.4 机制候选（§6 给逐谓词重构记录）；而 $(0,-1,(0,0,-4))$ 虽不在 T1/T2，却在 **class-2 八平方**（$d=(-,+,-)$、$t_\perp=0$）内【反例式复核，防把已覆盖点当新点】。$(1,-1,(-4,4,-4))$ 同理属 class-2 八平方（uvj-gram §3.4 已注明）。另注：分解必须对**单一**反线性对称性一致——混用 T1/T2 相容生成元的指数积一般不再保持任一对合，传播论证失效；故谓词按对称性分开判定。

### 2.4 η-不定度量收缩旁支与 Wei 判据的关系（t4 旁支的文献定位）

frontier/t4 的旁支（条件形式经 t6 校正）：$\eta=-\tau_x\otimes I$、实 η-正交场，判据为 $\eta\,h_{\rm eff}\succeq0\iff\|K_\parallel+(\lambda-\mu)I\|_2\le t_\perp$；**严格收缩** $\eta\,h_{\rm eff}\succ0$ 才对应严格 $<$（本文件与 t4 的 $\delta>0$ 用后者），其中 $h_{\rm eff}$ 自身**不定**；只有 $\eta=\pm I$ 分支才对应 $h_{\rm eff}$ 半正/负定。实收缩传播积 ⟹ $\det(I+B)\ge0$；$T^2=+1$（纯 $K$）实结构。文献定位：

- **判据级【原文条件】**：该机制就是 Wei 2024 的 (2)+(3)（§1.3）：$J_1$ 对称（$T^2=+1$）+ $J_2$ 斜对称（$iJ_2=\eta$ 不定度量）+ 不等式 (3)（收缩/散逸条件，对应"谱阈值"）——且原文 (e) 情形明确"coincides with Majorana reflection positivity"（1601.01994）。**不是新判据**。
- **模型级参数化【未查明】**：本次语料（§5）未见"双层 UVJ rung 模型 + $t_\perp$ 谱隙窗口 + $\mu$ 窗口"的参数化应用。Wei 2024 的新类是含配对项模型（非保粒子数 rung 模型）；1601.01994 的新例是单层模型；2512.09025 用 Kramers 而非 η-收缩。
- **等价机制去重【换算】**：层交换对称的 UVJ 模型的 $H$（$P=\tau_x\otimes I$ 与之对易）在**模型层**同时对 $T_2$ 与 $T_1=P\circ T_2$ 反线性不变；这只是模型层陈述，**不推出** T2 相容分解 T1 相容——逐场条件必须逐一检验（这正是项目 `Rung.Compatible` 逐生成元检查的做法），故"同一模型既 T2 又 T1"不构成两个独立机制。frontier 的旋转按其更正区分：$U_k=\exp(i\pi X\otimes\sigma_k/4)$ 保动能且**保持 $T_0$**；只有 $G_\ell=\exp[i\pi X\otimes(1+\sigma_\ell)/4]$ 给出 $T_{\rm phys}\mapsto iT_0$。两者属 t4 推导【进行中，未查新定论】；若 $G_\ell$ 路线成立，T2 锥种子可拉入 class-0——则相应参数点从"新区域候选"降为"可由原文条件+显式换基推出"。
- **信任边界**（captain 告诫，采纳）：谱窗判据是 $\|K_\parallel+(\lambda-\mu)I\|_2<t_\perp$ **本身**——$\mu\ne\lambda$ 对它**既不充分也不必要**：$\mu=\lambda$ 可能在窗内（$\|K_\parallel\|_2<t_\perp$ 时）也可能在窗外，$\mu\ne\lambda$ 同理；是否在窗内由范数与 $K_\parallel$ 谱宽、$t_\perp$ 共同决定；$\mu$ 窗口是算法可行域，不能推断零温掺杂，不是相图命题。同理，模型层 $T_1$ 不变性**不推出逐场 $T_1$ 相容性**（逐场需每个生成元单独相容；T2 相容分解一般不是 T1 相容分解）。

### 2.5 一阶必要条件与算法边界方向的已知结果

- 【本项目，非文献】[research.md](research.md) §矩条件 + `Moments.lean`：两粒子矩 $f(t)=\tfrac12(e^{-Ut}+e^{3Jt/4})$ 假设下 $4U\le3J$——这是**项目侧**的一阶必要条件样板，文献中未找到同型陈述（§5 语料内）。
- 【原文】2611.10039 附录 D：区分"有 $T$ 不变分解"与"高效算法适用类"；与 Troyer–Wiese 2005 的复杂度边界（sign problem NP-hard）同为算法边界参照。
- 【原文条件】1806.05405：2-局域 qubit 模型 stoquastic 性的严格分类（对象、判据与 AFQMC 不同，仅作"正权结构分类"方向的参照）。
- 【本次推导（t4/t6 侧，t3 代录待核）】有限格点、$\delta=t_\perp-\|K_\parallel+(\lambda-\mu)I\|_2>0$ 时电荷扇区能隙下界 $E_n-E_{2L}\ge\delta\,|n-2L|$，从而零温电荷锁定、高温可偏离。**语料内未直接覆盖**；最近邻：Golor–Wessel 2015 的半填充 p–h 扇区论证（无此 δ 型下界）、[2609.23942](https://arxiv.org/abs/2609.23942) 的 Lee–Yang 解析性（零点自由，非能隙下界）、大 $t_\perp$ 时 bonding–antibonding 电荷钉扎的定性物理（无此定量形式）。查新限定词见 §4 第 8 条；"无直接覆盖"不等同首创。

## 3. 第三层：【本次推导】汇总（本次检索语料内未见原文逐字陈述；不排除未检索文献已含等价形式）

1. §0 的 WZ 归一化裁决（两例内证）。
2. §2.2 T2 锥的 $(U,V,J)$ 闭式（各向同性与逐轴）。
3. §2.3 谓词序列与两个反例式复核（$(0,-1,(0,0,-4))\in$ class-2 八平方；$(\tfrac14,1,(2,1,4))$ 并集外）。
4. §2.4 的"层对称模型的 $H$ 同时对 T2 与 T1 不变（模型层），但 T2 相容分解不必 T1 相容"注记。

项目内既有推导（不在本文件重复）：八平方充要性（uvj-spec）、六射线消元闭式（uvj-literature §3）、RayCond 上界（uvj-psd）、联合 LP/字典结论（uvj-gram、uvj-verification）。

## 4. 优先查新方向（交 frontier / t6）

1. **Majorana positivity 转录**：把 [1601.01994](https://arxiv.org/abs/1601.01994) 两个判据的矩阵条件逐条转写进 UVJ 约定，验证 t4 η-旁支是其参数化实例（若是，旁支降级为"应用"）。
2. **Wei 2024 引文反查**（t6 部分完成）：全文已核，无双层 UVJ / μ 窗参数化；arXiv 全文检索 `"reflection positivity" + bilayer` 2026-12-21 命中 0。剩余：S2/Google Scholar 引文扫描该文的后续引用。
3. **Lee–Yang 交集**：核对 [2609.23942](https://arxiv.org/abs/2609.23942) 的费米子 Lee–Yang 类是否覆盖 (67)、T2 锥或 η-收缩区域；其"高效算法"结论与逐构型无符号的边界差别。
4. **电流态系列是否用过 $g_{t1..t3}$**：查 Capponi–Wu–Zhang 及后续双层电流论文是否已把 (68) 的 $x,a,y$ 射线用于实际模拟（决定六射线中哪些算"已被用过"而非仅"可导出"）。
5. **stoquastic/四模式交叉**：2611.10039 的四模式类与 1806.05405 分类的关系；`-gN(N-1)/2` 射线与 T2 锥 $J=0$ 切片的重合。
6. **未查明清单**：Troyer–Wiese 2005 已核（cond-mat/0408370，PRL 94,170201；逐字定理未核）；"Sign Problem Finds Its Bounds"（S2 引文表中出现，arXiv 未检索到）；"Paired and unpaired odd rings… Lean 4"（S2 引文表 2026 条目，arXiv 未检索到）——后者与本项目的 Lean 形式化路线直接相关，值得找到全文；2510.24405 后续版本是否更新区域；Ma CPL 42,110705 刊出版与 arXiv v1 的作者差异（Fan）未逐页核对。
7. **负 U 角落**：$U<V-J/4$（强同层吸引）在 T2 锥内（$U$ 充分负时），故 uvj-gram §3.3 的两个 WZ-(67)-外点必须同时对照 §2.1 闭包与 §2.2 锥，不得只对照 (67)。
8. **电荷扇区能隙下界**（§2.5 末条）：限定查新词——`bilayer Hubbard` + `bonding antibonding gap` + `charge gap` / `charge pinning` / `rung double occupancy`（限 rigorous / lower bound / theorem）；"exciton condensation" 严格结果线；范围只限双层 Hubbard/激子凝聚类；命中即对照 δ 形式是否相同；无直接覆盖也不等同首创。

## 5. 查新语料与局限

- Semantic Scholar：WZ 2005 `citationCount=157`（API，2026-12-21），157 条引文标题已全部人工过筛，相关者 ≥20 条列入 §1/§2；**未逐篇打开正文**。
- arXiv API 定向检索：Capponi 2004（定位 cond-mat/0408370 旁的 cond-mat/0403585）、Wei 半群、nanographene/Lean、odd rings、"finds its bounds"、`"reflection positivity" + bilayer`（0 命中）；Troyer–Wiese 已改由 abs 页直接核实。
- 全文抓取并逐式核对：WZ 2005（ar5iv，§III/§V/§VI 关键式 (36)–(39)、(60)–(69) 及 T2 段）、Wei 2024（ar5iv，§III–V (1)–(3)、Table I；另以 arXiv v3 HTML 复核 §V(f) 例 (15)–(18) 与迹不等式 (19)，两渲染版式号不同已分别注明）；其余文献依据摘要 + 项目既有核对记录。
- 局限：S2 引文覆盖低于 Google Scholar；未检索 INSPIRE/Scopus；中文文献未系统检索；"未发现"仅指本次语料内未发现，不构成完备性证明。

## 6. t6 候选覆盖复核（2026-12-21，对 t4 证书的主动重构尝试）

**对象**：t4 的四维相对开域 $V>0,\ x=J_x>0,\ y=J_y>0,\ z=J_z>0,\ 4(U+V)=x-y+z,\ y<4V,\ \delta=t_\perp-\|K_\parallel+(\tfrac U2+V-\mu)I\|_2>0$；内点 $(U,V,J_{x,y,z})=(\tfrac14,1,2,1,4)$，$t_\perp=4$，$\mu=\tfrac{17}8$，$\lambda=\tfrac98$，$\delta=1$。

**参数化自洽性**【换算，独立复核】：由 $-\tfrac V2L^2-\tfrac x2\Delta_x^2-\tfrac z2\Delta_z^2+\tfrac y2\Sigma_y^2$ 展开（$L^2=N+2D-2M$，$\Sigma_k^2,\Delta_k^2=\tfrac N4-\tfrac D2\pm2S_{1k}S_{2k}$）得 $U=-V+\tfrac{x-y+z}4$、$V_{\rm chan}=V$、$J_{x,y,z}=x,y,z$，即 $4(U+V)=x-y+z$ ✓，与 t4 约束一致；$N$ 线性项归 $\lambda$。

**逐谓词重构尝试**（被动检索之外，主动用已知方向+非负组合+合法变换覆盖）：

1. **(67)**：**不适用**——(67) 是 WZ 各向同性三射线子锥（$g_{v2}$ 为单一耦合），不能把其中的 $J$ 单独换成 $J_x$ 逐轴判负；本内点各向异性，(67) 没有直接的逐轴版本。排除证据见第 2 条的逐轴推广 LP。
2. **T1 六射线闭包（逐轴，含 $g_{t3k}$ 推广）**：射线 LP 不可行，矛盾式干净——记 $s,r,q,m_k,n_k,p_k$ 为**本项目归一化射线权重**（§2.1 表各射线的非负乘数，已折算自旋/密度归一化；**不是** WZ (68) 的裸 $g$ 系数）：$s\ \widehat{=}\ g_{v1}$ 射线（各向同性）、$m_k\ \widehat{=}\ g_{v2k}$、$n_k\ \widehat{=}\ g_{t2k}$、$p_k\ \widehat{=}\ g_{t3k}$、$q\ \widehat{=}\ g_{t1}$、$r\ \widehat{=}\ g_c$。由 $V=1$：$s=1+r+q+p_x+p_y+p_z$；代入 $J_y$ 方程 $s+m_y+n_y-p_y+p_x+p_z=\tfrac14$ 得 $r+q+m_y+n_y+2(p_x+p_z)=-\tfrac34<0$，与全体权重非负矛盾 ✗。**故该内点不能用 T1 六射线的任何非负组合（含逐轴推广）实现**。
3. **T2 锥**：$U=\tfrac14>-|V|-\tfrac14\textstyle\sum_k|J_k|=-1-\tfrac74$ ✗。
4. **八平方并集**：$V=1>0$ 破 class0；class1–3 需 $t_\perp=0$，本点 $t_\perp=4$ ✗。
5. **RayCond**：$4V=4\le J_y=1$ 不成立 ✗（RayCond 是 class-0 字面 Gram 通道的必要上界 ⟹ 本点不可能由 class-0 字面通道实现）。
6. **合法 p–h 变换**（Huang 2018 / Golor–Wessel / Wei §V(f) 两组分例机制）：对一层作 p–h 使 $V\mapsto-V$ 并把 $-t_\perp(\tau_x\otimes I)$ 变成配对项，离开 UVJ 保数族，且依赖特定填充；对 $t_\perp=4$、$V=1$、$J>0$ 的本点不构成合法重构 ✗。
7. **文献切片**（§1.4 表）：各切片 $V=0$ 或 $U=0$ 或特殊填充/格点/含配对条件，无匹配 ✗。

**结论与限定**：在"已知通道 + 允许换基 + p–h 变换"清单的主动重构意义下，该内点未被覆盖；t4 的"严格超出普通 TR 锥 ∪ RayCond（$t_\perp=0$ 再允许双轴翻号）"与本次独立复核一致。**这不是完备性证明**：只排除了上列通道；机制级 = Wei case (e)（判据已知，t4 已定位"UVJ 应用，不声称新判据或全球首创"）；应用级参数化在语料内未见。**不能从"未检出"推断首创。**

**有限温/零温分界与电荷扇区能隙 vs Wei/Majorana**：Wei 2024 的可用件是——迹不等式（v3 HTML 式 (19)）算符层正性、strict reflection positivity ⟹ 有限系统基态唯一（其引 [39,40]）、其 §V(f) 两组分方格例（v3 HTML 式 (15)–(18)）在 $t_\perp\ne0$ 的**单粒子**隙评注；三者均非 $E_n-E_{2L}\ge\delta|n-2L|$ 型电荷扇区下界，也无有限温偏差界。t4 的电荷锁定命题在语料内无直接覆盖（查新词见 §4.8）；Wei §V"多层系统逐块组合"展望是机制级先声，不构成覆盖。
