# 双层 U–V–XYZ：共同 Kramers 的边界与实收缩分支

沿用[未平移模型](uvj-spec.md)。有限的非空晶格有 $m$ 个 rung，单粒子次序为 $(1↑,1↓,2↑,2↓)$，
$$
h=(K_\parallel-\mu I)\otimes I_4-t_\perp I_m\otimes X,\qquad
H=d\Gamma(h)+\sum_r H_{\rm int}(r),\qquad H_{\rm int}=UD+VM+\sum_k J_k S_{1k}S_{2k}.
$$
这里 $K_\parallel$ 实对称，$X=\tau_x\otimes I_2$，$S=c^\dagger\sigma c/2$；$N,L$ 为密度和、差，$\Sigma,\Delta$ 为自旋和、差。$Q(A)=c^\dagger A c$，$Q_{ak}=Q(\tau_a\otimes\sigma_k)$，指标 $0$ 表示单位。$\mu$ 是本式中的**共同化学势**，未把相互作用平移计入 $\mu$。

**结论与范围。**

* 对任意共同 $\mu$，若要求同一固定的保数 Kramers 对称性、非负混合权、真空至二粒子扇区在小步长一阶匹配，§1–3 给出充要条件。单负轴三重态即使 $t_\perp\ne0$ 也可由普通时间反演下的一个**完整 UVJ 种子**保动能换基得到。没有超出逐轴化已知方向及其相容组合的增量。
* 放弃共同 Kramers，改用实收缩，§4–6 给出**严格位于上述整个并集之外**的四维相对开域（有层间带隙、排斥 $V$、三轴独立），另有五维空带/满带分支。仍是原动能，但增加了共同 $\mu$ 的谱条件。严格带隙下零温锁在半填充，有限温不必半填充。
* 这是相对于指定基准的模型参数扩区，**不是新的普适非负性判据**。它属于 [Wei, PRB 110, 075146 (2024), §§III–V，式 (2)(3)、表 I(e)](https://arxiv.org/html/1712.09412v3) 的收缩半群。关于既有论文的覆盖程度，见[原文对照](uvj-prior-art.md)；以下没有假定已穷尽文献。

## 1. 从共同 Kramers 正权混合得到局域必要条件

写 $\Gamma(B)=\bigoplus_n\wedge^nB$，$\wedge^0B=1$，$d\Gamma_n$ 是在第 $n$ 扇区的导数。$W$ 表示相互作用的二粒子矩阵：只在每个 $\wedge^2\mathbb C^4_r$ 上有局域块，跨 rung 扇区为零。记
$$
\begin{aligned}
\mathcal P&:\quad U\le-|V|-\tfrac14\sum_i|J_i|,\\
\mathcal R(J)&:\quad J_i\ge4V,\quad J_i+J_j\ge0\ (i\ne j),\\
&\hspace{28mm}4|U|\le\sum_iJ_i-4V-8\max(0,V,-\min_i J_i/4).
\end{aligned}
$$
其中 $\mathcal R$ 是 [RayCond](../Detmc/UVJRayCone.lean)；$U,V$ 固定时略记其参数。

**假设。** 对趋向零的一列 $d>0$，有非负测度混合的保粒子数单粒子矩阵 $B$，每片每个 $B$ 与**同一个** $T=R\mathcal K$ 交换，$R$ 酉、$R\bar R=-I$，$\mathcal K$ 表示复共轭。可先把公共真空常数从 $H$ 中减掉：混合总质量须为 $1+o(d)$，除以它得到概率测度不改变一阶项。要求期望存在并且
$$
\mathbb E B=I-dh+o(d),\qquad
\mathbb E\wedge^2 B=I-d(d\Gamma_2(h)+W)+o(d).
$$
这里 $B$ 可为整片有序积，不强加独立高斯、小振幅或空间局域性。仅知道某一温度的配分函数、路径非负或某个子空间的单个矩，不蕴含这些假设。

**结论。** 这种表示存在当且仅当
$$
\boxed{\mathcal P\ \lor\ \mathcal R(J)\ \lor\
\left(t_\perp=0\ \land\ \exists d_i\in\{\pm1\},\ \prod_i d_i=1,\ \mathcal R((d_iJ_i)_i)\right).}
$$
存在方向用 §3 的各个独立平方、补偿一体项和标准有限维 Lie–Trotter 乘积即可；这里只要求一阶正确，不声称不对易平方的有限步长合并精确。

**证明：闭性不能省略。** 令 $A_d=(B-I)/\sqrt d$。恒等式 $\wedge^2(I+C)=I+d\Gamma_2(C)+\wedge^2 C$ 消去整个一体漂移，故 $\mathbb E\wedge^2 A_d\to-W$。将二形式看成反对称矩阵，$(\wedge^2 A)(Z)=AZA^T$。$R^T=-R$，$AR=R\bar A$ 给出
$$
(\wedge^2 A)(R)R^\dagger=ARA^T R^\dagger=AA^\dagger.
$$
后一式用 $RA^T=A^\dagger R$，它由 $AR=R\bar A$ 转置并代入 $R^T=-R$ 得到。因此 $\mathbb E\|A_d\|_F^2$ 等于 $\operatorname{tr}[(\mathbb E\wedge^2 A_d)(R)R^\dagger]$，既有限又一致有界。在与 $T$ 交换的矩阵**实**空间选 Frobenius 正交归一基，未中心化二阶矩为实 PSD 矩阵、迹有界，可取收敛子列。$\wedge^2 A$ 的各项是实坐标的二次式，故对极限矩阵做有限秩分解得到
$$
-W=\sum_\nu\wedge^2 A_\nu,\qquad A_\nu R=R\bar A_\nu. \tag{1}
$$
这一步并未假定任意 PSD 锥的线性像闭。由一体、二体矩匹配，$h$ 与 $T$ 交换，$W$ 与诱导的 $\wedge^2T$ 交换。

**对称性自动局域化。** 先排除全零相互作用（已在两锥中）。$P=\sum_\nu A_\nu A_\nu^\dagger\succeq0$ 满足 $PR=-W(R)$，右边是按 rung 分块的反对称矩阵；$P=[(PR)(PR)^\dagger]^{1/2}$ 也分块。$P$ 可逆：每个 $\operatorname{im}A_\nu\subseteq\operatorname{im}P$，于是 $\operatorname{im}W\subseteq\wedge^2\operatorname{im}P$。每个 rung 上，若 $U\ne0$，两种双占据之和在像中；若 $U=0$ 而其余参数非零，§2 的四个 Bell 能量不可能全零，故有相应 Bell 态在像中。两种情形该二形式作为反对称矩阵都在本 rung 上满秩，列空间被 $\operatorname{im}P$ 包含，遍及所有 rung。这就推出 $R=P^{-1}(PR)$ 分块。压缩 (1) 到每个局域二粒子块，只需将 $A_\nu$ 换成 $A_{\nu,rr}$，仍与局域 $T_r$ 交换。由 $h_{rr}$ 还知 $t_\perp\ne0$ 时 $T_r$ 必与 $X$ 交换。

**可选延伸：固定的非等距反线性结构。** 若只给 $T^2=-I$，不先假定等距，而 $h,W$ 厄米，先令 $M=T^\dagger T=\overline{R^\dagger R}=(RR^\dagger)^{-1}$。由一阶矩的交换性和厄米性，$h$ 与 $M$、$W$ 与 $\wedge^2 M$ 分别交换，故也与相应正四次根交换。$TMT^{-1}=M^{-1}$，于是 $M^{1/4}TM^{-1/4}=TM^{-1/2}$ 等距。将全部 $B$ 同时作此相似变换保留目标、矩和行列式，回到上述证明。这不是对随路径或步长任意变化的 $T$ 的排除。

## 2. 四模式上连续的 Kramers 选择为何不再扩区

用 $ab=e_a\wedge e_b$（从 1 编号），共用下列按行排列的正交归一基（每个向量均除以 $\sqrt2$）：

| 记号 | 分子 | $W$ 本征值，$s=\sum J_i$ |
|---|---|---|
| $D_+$ | $12+34$ | $U$ |
| $iD_-$ | $i(12-34)$ | $U$ |
| $iS$ | $i(14-23)$ | $E_S=V-s/4$ |
| $T_x$ | $13-24$ | $E_x=V+s/4-J_x/2$ |
| $iT_y$ | $i(13+24)$ | $E_y=V+s/4-J_y/2$ |
| $T_z$ | $14+23$ | $E_z=V+s/4-J_z/2$ |

直接作用 $\sigma_i\otimes\sigma_i/4$ 即得。它们也是 $12\leftrightarrow34,13\leftrightarrow-24,14\leftrightarrow23$ 并复共轭的 Hodge 实结构的不动基。

**$t_\perp\ne0$。** 在成键、反键基中，与 $X$ 交换的 $R$ 是两个 $2\times2$ 反对称酉块，各为相位乘 $i\sigma_y$。忽略共同相位后恰为
$$T_\theta=e^{i\theta X}T_P,\qquad T_P=(I\otimes i\sigma_y)\mathcal K,\quad T_0^{\rm class}=XT_P.$$
上标表示项目的 class 0，避免与 $\theta=0$ 混淆。两端 $\sin\theta=0$ 或 $\cos\theta=0$ 分别给普通时间反演与 class 0。由于 $W$ 本身在 $T_P$ 下不变，还须与 $\wedge^2 e^{i\theta X}$ 交换。后者只在 $(D_+,iS)$ 平面旋转 $2\theta$：$d\Gamma_2(X)$ 以系数 2 交换 $D_+,S$，杀掉其余四个向量。因此非端点强制 $U=E_S$。反过来有此简并，$e^{i\theta X/2}$ 保持 $W,h$，并将 $T_P$ 变成 $T_\theta$；反向共轭消去 $\theta$。这涵盖了任意附加简并。

**$t_\perp=0$。** 任一反对称酉 $R$ 都是 $g(I\otimes i\sigma_y)g^T$ 乘共同相位：取两个互相正交的 Kramers 对作基，再调 $g$ 的共同相位使 $g\in SU(4)$。在上表实空间 $\wedge^2 SU(4)=SO(6)$：酉性与行列式 1 保持上述 Hodge 结构；核只有 $\pm I$（对角化后任意两本征值之积为 1），故像的维数为 15，等于连通的 $SO(6)$ 的维数，因而满射。去掉共同相位后，$\wedge^2 T_P$ 在实空间上为 $\operatorname{diag}(1,-1,-1,-1,-1,-1)$；一般 $T$ 因此给 $2rr^T-I$，其中 $r=(\wedge^2 g)D_+$ 也是 $R$ 对应的归一化二形式。它与实对角 $W$ 交换，恰要求 $r$ 位于某个**单一本征空间**。在其内转到一根坐标轴（符号无关），保持 $W$ 不变；此 $SO(6)$ 旋转可提升到 $SU(4)$，此时空间动能是内部标量，不受影响。前两轴是 $T_P$ 与其层相位等价者；后三重态轴与 $iS$ 对应项目 $c=1,2,3$ 与 $0$。当 $t_\perp=0$，在第二层统一作 Pauli 旋转，把 $c=1,2,3$ 拉回 $0$，翻转两条 $J$ 轴。故无连续剩余类。

## 3. 两个端点的消元及整种子去重

**一阶到平方。** 压缩后的 $A=H+iK$，$H,K$ 厄米。反酉 $T$ 下 $H$ 偶、$K$ 奇。$\wedge^2(A^\dagger)=(\wedge^2 A)^\dagger$，取 (1) 的厄米部分，混合极化项消去，只留 $\wedge^2 H-\wedge^2 K$。算符 $Q(M)^2-Q(M^2)$ 是正规序二体项，二粒子限制为 $2\wedge^2 M$；二体矩阵唯一确定其全 Fock 延拓（在有序粒子对上逐个写 $c_i^\dagger c_j^\dagger c_l c_k$）。故等价于偶负、奇正的平方加一体修正。

**对角化投影。** 对 $T_P,T_0^{\rm class}$ 都可以只在局域相互作用等式上对 16 个 $\tau_a\otimes\sigma_b$ 的共轭平均。它们保持目标，每个只把对应 $T$ 变到相差相位；不同 Pauli 字的共轭符号是不同的正交字符（两个字之积非标量，总有一个字与其反对易）。所以消去全部非对角平方交叉项，每个对角权重仍非负。平均不是改动动能，最后单独检验原动能。

* class 0 再用层相位 $\mathrm{diag}(1,i)\otimes I$ 平均，保持相互作用且只把 $T_0^{\rm class}$ 乘相位，使同轴键与电流等权。由[射线恒等式](uvj-gram.md)和 [ray_region_iff](../Detmc/UVJRayCone.lean) 恰得 $\mathcal R$。标准构造：$V>0$ 取单态 $h=V$；有负轴 $J_k<0$ 则取对应三重态 $r_k=-J_k/4$；否则全零。剩余八平方用[投影公式](uvj-spec.md)，在剩余的 $\lambda$ 上补 $h-\sum r_i$。
* $T_P$ 下，$Q_{x0},Q_{y0},Q_{xk},Q_{yk}$ 在 $H$ 中允许的平方符号依次为 $-,+,+,-$。而 $Q^2/2$ 从 $34$ 到 $12$ 的 pair hopping 振幅依次为 $+1,-1,-1,+1$，即单粒子右上块的行列式。带符号后全非正；目标为零，强制这些权重全为零。余下
$$H_{\rm int}=\lambda N+\sum_k(A_k\Sigma_k^2+B_k\Delta_k^2)-C N^2-E L^2,$$
四种系数均非负；$J_k=2(A_k-B_k)$，$V=2(E-C)$，$-U=\sum(A_k+B_k)/2+2(C+E)$，$\lambda=U/2+2(C+E)$。所以必须满足 $\mathcal P$；反向取 $a=-U-\sum|J_k|/4$，
$$A_k=(|J_k|+J_k)/4,\quad B_k=(|J_k|-J_k)/4,\quad C=(a-V)/4,\quad E=(a+V)/4.$$
密度均为实场，自旋均为虚场，原动能相容。两类下任意格点有序路径均由共同 Kramers 给出 $p\det(I+B)\ge0$（$p\ge0$）。此处普通时间反演是[文献基准 §1.1、2.2](uvj-prior-art.md) 的 WZ $T_2$ 的逐轴推广，不是项目的 $c=2$。

**为何单个负轴也不是独立新射线。** 互异 $k,j,\ell$，令 $P_\pm=(1\pm\sigma_\ell)/2$，
$$G_\ell=e^{i\pi\tau_x\otimes(1+\sigma_\ell)/4}=I\otimes P_-+i\tau_x\otimes P_+.$$
它与 $X$ 交换、可在各 rung 一致使用，$G_\ell T_PG_\ell^\dagger=iT_0^{\rm class}$。对单粒子矩阵按 $M\mapsto GMG^\dagger$ 共轭，自旋和 $\Sigma_j\mapsto-\epsilon_{\ell j k}Q_{xk}/2$，差 $\Delta_k\mapsto Q_{yk}/2$。于是整个 UVJ 恒等式为
$$
\underbrace{2(\Sigma_j^2+\Delta_k^2)-N}_{(U,V,J_k,J_j,J_\ell;\lambda)=(-2,0,-4,4,0;-1)}
\quad\longmapsto\quad
\underbrace{(Q_{xk}^2+Q_{yk}^2)/2-N}_{(0,-1,-4,4,4;-1)}.
$$
两边对任意同一 $t_\perp,\mu$ 均成立，二粒子谱均为 $(-2,-2,-2,0,0,2)$。这不要求中间模型含 pair hopping。另一种更宽的去重口径允许独立旋转每个平方，仅总和回 UVJ：$U_k=e^{i\pi\tau_x\otimes\sigma_k/4}$ 保持动能与 class 0，把 $L$ 变成 $Q_{yk}$，$U_\ell$ 把 $\Sigma_j$ 变成 $\pm Q_{xk}/2$。所有场仍共享 class 0，故任意非负组合合法。**不是**说任意锥内和都能通过同一个整体旋转变成普通时间反演模型；也不能无条件相加各自使用不同 Kramers 的两份分解。

## 4. 非 Kramers：带隙内的四维解耦

取 $t=t_\perp>0$（负号可由第二层整体负号翻转），$x=J_x,y=J_y,z=J_z$。令
$$
\boxed{V,x,y,z\ge0,\quad 4(U+V)=x-y+z,\qquad
\delta=t-\|K_\parallel+(\lambda-\mu)I\|_2\ge0,\qquad \lambda=U/2+V.} \tag{2}
$$
谱范数针对不含 $-\mu I$ 的实对称 $K_\parallel$ 作上述平移；若其谱端点为 $a,b$，即 $\lambda+b-t\le\mu\le\lambda+a+t$。由 $L^2=N+2D-2M$，$\Sigma_k^2,\Delta_k^2=N/4-D/2\pm2 S_{1k}S_{2k}$，有精确的全 Fock 恒等式
$$
H_{\rm int}=\lambda N-\tfrac V2L^2-\tfrac x2\Delta_x^2+\tfrac y2\Sigma_y^2-\tfrac z2\Delta_z^2. \tag{3}
$$
在 $V,x,y,z>0,\ y<4V,\ \delta>0$ 上，这给出五维相互作用空间内的**四维相对开域**（再要求 $x+z>4V+y$ 即有 $U>0$）。不等式 $J_y\ge4V$ 严格失败；$4U+4V+x+y+z=2(x+z)>0$ 又排除 $\mathcal P$。故 §1 所有共同 Kramers 正权混合都不行，包含允许的相容非负组合以及任何保数保动能酉换基后的组合：若存在就能将共同 $T$ 和矩阵一起拉回，与 §1 矛盾。这里排除的不是把互不相容的锥在系数空间里机械相加；(3) 本身就是普通时间反演密度项和 class 0 自旋项的混用，必须另证正性。也没有排除任意 Bogoliubov/粒子–空穴、Pfaffian 或其他算法。

**精确相对内点。** 取 $K_\parallel$ 为三角形负邻接矩阵（对角 0、非对角 $-1$，谱 $-2,1,1$），
$$
(U,V,J_x,J_y,J_z;t,\mu)=(1/4,1,2,1,4;4,17/8).
$$
此时 $\lambda=9/8,\ \delta=1$，(3) 的四个平方系数依次为 $-1/2,-1,1/2,-2$。二粒子能级按 §2 顺序为 $(1/4,1/4,-3/4,7/4,9/4,3/4)$；$J_y-4V=-3$，$-4U-4|V|-\sum|J_i|=-12$。原图非二分，交换均正、互异，动能没有交错势、反向掺杂或自旋依赖。

**逐场。** 对 $gQ(M)^2$，取独立标准实高斯 $\xi$，指数为 $\xi\sqrt{2d|g|}\,M$（$g<0$）或乘 $i$（$g>0$）。其 Fock 提升的高斯积分等于 $e^{-dgQ(M)^2}$，系数为零则关闭。将 $\lambda N$ **先合入**一体项 $h_* =h+\lambda I$，用 $e^{-d h_*}$ 作动能因子；不能把 $\lambda I$ 单独当作不定度量收缩。取 $\eta=-I_m\otimes X$。忽略实数倍和格点投影，四场生成元为
$$
\tau_z\otimes I,\quad \tau_z\otimes\sigma_x/2,\quad iI\otimes\sigma_y/2,\quad \tau_z\otimes\sigma_z/2.
$$
密度差、$x,z$ 自旋差为实对称且与 $X$ 反对易；$y$ 自旋和乘 $i$ 为实反对称且与 $X$ 对易。故全部实，且 $A^T\eta+\eta A=0$，指数保持 $q(v)=v^\dagger\eta v$。$h_*$ 与 $\eta$ 交换，$\eta h_*\succeq\delta I$（在 $X=\pm1$ 两块上分别为 $tI\mp(K_\parallel+(\lambda-\mu)I)$）。这不是 $h_*$ 本身正定。动能演化 $v(u)=e^{-u h_*}v$ 给
$$
\tfrac{d}{du}q(v(u))=-2v(u)^\dagger\eta h_*v(u)\le-2\delta\|v(u)\|^2. \tag{4}
$$

**行列式。** 路径 $B$ 是任意有限个上述实因子的有序积。每一步均不增加 $q$，若 $\delta>0$ 且总动能时间 $\beta>0$，对每个非零向量严格下降（指数可逆）。不可能有 $Bv=-v$；把每个指数的生成元同乘 $s\in[0,1]$，除起点外仍严格，$\det(I+B_s)$ 为连续实函数，起点为 $2^{4m}$，故终点为正。即使有其他实负特征值或不可对角化也成立。若只有弱不等式，令 $B_s$ 右乘 $e^{-\epsilon s\eta}$，其自身对 $s>0$ 严格收缩，因为 $\eta^2=I$；再令 $\epsilon\downarrow0$ 得 $\det(I+B)\ge0$。乘任意非负高斯权不改变结论。这里只保证非负，不给出有限步长无误差、采样效率或条件数保证。

**对照 Wei 的原始判据。** 对每个实生成元 $G=K+S$，$K=(G-G^T)/2$，$S=(G+G^T)/2$，令 $\gamma=(c+c^\dagger,-i(c-c^\dagger))$（按两组分列）。则
$$
Q(G)=\operatorname{tr}(G)/2+\gamma^T A\gamma/4,\quad
A=\begin{pmatrix}K&iS\\-iS&K\end{pmatrix},\quad
J_1=\begin{pmatrix}I&0\\0&-I\end{pmatrix},\quad J_2=\begin{pmatrix}0&\eta\\-\eta&0\end{pmatrix}.
$$
常数指数为正，$J_1,J_2$ 实正交、反对易；$J_1^TAJ_1=\bar A$。矩阵 $i(J_2A-\bar A J_2)$ 的对角块均为 $\eta S+S\eta$，上、下非对角块分别为 $\pm i(\eta K-K\eta)$，故酉等价于 $D\oplus\eta D\eta$，其中 $D=\eta G+G^T\eta\preceq0$。恰为 Wei 的 (2)(3)、case (e)；无需借用平方根选支来证明上述保数行列式。若把所有适用于一般收缩半群的模型都算作“已覆盖”，(2) 就在其中；这里新增的是相对共同 Kramers 的**显式 UVJ 参数化与分离证书**。

## 5. 严格带隙的填充限制

下面的能量均含 $-\mu N$。固定有限体积，取 $\delta>0,\ \beta>0$。对路径的特征向量 $Bv=bv$，由 (4) 及 $|q(v)|\le\|v\|^2$，沿动能有 $q'\le-2\delta|q|$，场保持 $q$。
若 $q(v)>0$，终点 $|b|^2 q(v)>0$，中间始终为正，积分给 $|b|\le r=e^{-\beta\delta}$；若 $q(v)<0$，同理 $|b|\ge1/r$；$q(v)=0$ 与严格下降冲突。把各场连续缩到零、保持全部动能时间不变，没有特征值能穿过单位圆。因此按代数重数计，内、外各 $2m$ 个，和无场时一致。无需假定整组特征向量构成基。

写 $D_B(w)=\det(I+w B)$。按重数因式分解：
$$
D_B(w)=w^{2m}\prod_{\rm out} b\;\prod_{\rm out}(1+w^{-1}/b)\prod_{\rm in}(1+wb).
$$
次数 $n$ 项至少取 $|n-2m|$ 个小因子，$D_B(1)\ge(1-r)^{4m}\prod_{\rm out}|b|$。对系数和 $w=1$ 的对数导数分别有
$$
\frac{|[w^n]D_B(w)|}{D_B(1)}\le\left(\frac{2}{1-r}\right)^{4m}r^{|n-2m|},\qquad
\left|\frac{D'_B(1)}{D_B(1)}-2m\right|\le\frac{4mr}{1-r}. \tag{5}
$$
单路径的系数不必非负。由 $\Gamma$ 的乘法性与子式公式，$[w^n]D_B=\operatorname{tr}\wedge^n B$，又 $\Gamma(e^A)=e^{d\Gamma(A)}$（在各外幂扇区对 $\wedge^n e^{uA}$ 求导）。有限 Trotter 切分下逐项积分可交换：有限个高斯有所有有限指数矩，所有矩阵范数至多按各场绝对值的线性函数的指数增长。因此对 (5) 乘正权作分子、分母分别积分，用三角不等式，**先**在固定 $m,\beta$ 下取 Lie–Trotter 极限，得到左边相应的 $Z_n/Z$ 与 $|\langle N\rangle-2m|$ 上界。特别地
$$
\big|\langle N\rangle/m-2\big|\le\frac{4}{e^{\beta\delta}-1}.
$$
若 $\delta$ 有体积一致的正下界，这个密度界也一致。固定有限体积再令 $\beta\to\infty$，$-\beta^{-1}\log(Z_n/Z)\to E_n-\min_j E_j$，$E_n$ 为第 $n$ 扇区最低能量。由 (5)，只有 $2m$ 扇区能达到全局最低能量，且
$$\boxed{E_n-E_{2m}\ge\delta|n-2m|.}$$
故没有零温掺杂的主张。反之，有限温并不强制半填充。例如 $\operatorname{tr}K_\parallel=0$ 时，$\beta=0$ 各模式独立占据概率 $1/2$，$\operatorname{Var}(N)=m$，每 rung 的 $N$ 与 $D,M$ 协方差依次为 $1/2,1$，与自旋交换、非对角跃迁的协方差为零。故
$$\langle N\rangle=2m-\beta\operatorname{Cov}_{0}(N,H)+O(\beta^2)=2m+\beta m(\mu-\lambda)+O(\beta^2).$$
精确点 $\mu-\lambda=1$，足够高而有限的温度下确实偏离半填充；不能由此推断任意有限温、任意体积下均偏离。

## 6. 实正交的空、满带对照

另取 $x=J_x/4,y=J_y/4,z=J_z/4$（本节才除以 4）。令
$$-U\ge|y|,\quad -V\ge |x|+|z|,\quad c=(-V+x+z)/2,\quad \lambda=U/2+V.$$
用下表 $H_{\rm int}=\lambda N+\sum w_{ak} Q_{ak}^2/2$：

| $ak$ | $0y$ | $zy$ | $xy$ | $y0$ | $yx$ | $yz$ |
|---|---:|---:|---:|---:|---:|---:|
| $w_{ak}$ | $(-U+y)/2$ | $(-U-y)/2$ | $c$ | $-V-c$ | $c-x$ | $c-z$ |

权重全非负，$w_{xy}+w_{y0}=w_{yx}+w_{yz}$ 消去 pair hopping。其余系数由 §3 的键/电流射线展开得到：单个键或电流的保层粒子数部分为等权对的一半，余下只有 pair hopping；一体项为 $-\sum w_{ak}/2=\lambda$。各 $i\tau_a\otimes\sigma_k$ 均为实反对称。若 $a,b$ 仍是空间谱端点，则
$$\mu\le\lambda+a-|t|\quad\text{或}\quad\mu\ge\lambda+b+|t|$$
分别使 $h_*\succeq0$ 或 $h_*\preceq0$，适用 §4 的 $\eta=+I$ 或 $-I$。后者也可用逆积是实收缩且 $\det B>0$，$\det(I+B)=\det(B)\det(I+B^{-1})$。严格端点内由 §5 同一论证把 $2m$ 分别换成 $0,4m$，零温锁定空、满带；等号时不保证唯一电荷。此处分界对相互作用是五维的，但物理用途与带隙分支不同。

例：$(-1,-2,-4,1,2)$，仍取负三角形，$t=1/2$，$\lambda=-5/2$；$\mu=-6$ 或 $0$ 两端分别有余量 1。$J_x+J_y=-3<0$，$-4U-4|V|-\sum|J|=-11<0$，全部严格，故有开邻域在共同 Kramers 之外。边界种子 $(0,-1,0,0,-4)$ 则只等于 $-2\sum_\sigma n_{1\sigma}n_{2\sigma}$，且 $t=0$ 时由原四类覆盖，不能将其当作发现证据。

## 7. 复现与信任边界

在仓库根目录运行：

```sh
python -m experiments.uvj_frontier
python -m pytest Tests/test_uvj_frontier.py -q
lake build Detmc.UVJFrontierPath
```

* [Python](../experiments/uvj_frontier.py) 与[测试](../Tests/test_uvj_frontier.py) 用有理实虚部对检验 16 态 CAR 恒等式、全部六个有序轴旋转、二形式与反射、逐场条件、阈值和破坏性例。有限重放是交叉检查，不以其代替以上实数域证明。
* [UVJFrontier.lean](../Detmc/UVJFrontier.lean) 的 `fits_iff`、`Fits.rewrite`、`hs_sq`、`sign` 分别核查普通 TR 八平方系数、16 态重写、HS 归一化和任意有限格点有序词；`strict_separation` 只排除普通 TR 严格内部点的逐轴符号翻转射线条件，**不**排除 $G_\ell$ 一类跨对称性换基。
* [UVJFrontierGap.lean](../Detmc/UVJFrontierGap.lean) 的 `gap_rewrite`、`gap_separation` 核查 (3) 和 $y<4V,\ x,z>0$ 下对两锥的严格分离。`det_nonneg_of_path` 在给定偶函数 $q$、从单位开始的弱收缩实矩阵路径和严格正则化路径时证明 $\det(I+B)\ge0$。以上各声明 `#print axioms` 仅有 `propext, Classical.choice, Quot.sound`。
* [UVJFrontierPath.lean](../Detmc/UVJFrontierPath.lean) 消去了上一条对整路径收缩和外加严格正则化路径的假设。`form_deriv`、`Dissipative.contracts`、`regularizer_strict` 证明沿 $e^{sA}$ 的二次型导数、弱收缩及 $e^{-s\eta}$ 的严格下降；`det_nonneg_of_dissipative` 仅需实对称对合 $\eta$ 和各生成元 $-(A^T\eta+\eta A)\succeq0$，即得任意有序指数积行列式 $\det(I+\prod e^A)\ge0$。`Gap.field_complex`、`Gap.field_skew`、`Gap.local_skew` 核对四个带相位实场与项目复矩阵的逐项对应、局域及格点提升后的斜对称。
* `Gap.sign_of_kinetic` 只需 $\eta h_*\succeq0$ 与 $d\ge0$。在 `Gap.effective_pos`、`Gap.sign` 中进一步化为两个**空间** PSD 条件：给定已移位 $K_*=K_\parallel+(U/2+V-\mu)I$，检验 $tI\pm K_*\succeq0$ 即可。Lean 用 $\eta h_*=(tI-K_*)\otimes(I+X)/2+(tI+K_*)\otimes(I-X)/2$ 证明，允许等号、任意有限次序、实样本和重复。`Gap.Term.aux` 的实数参数包含实振幅及场值，符号结论不要求它遵循特定分布。
* `Gap.triangle_sign` 把 §4 精确点的移位和两份有理 PSD 分解都代入，**不再需要动能前提**：对 $d\ge0$ 的每个三角形路径直接得非负行列式。记 $J_{\rm all}$ 为三阶全 1 阵，$K_*=-J_{\rm all}$，则 $4I-J_{\rm all}=(2I-J_{\rm all}/3)^T(2I-J_{\rm all}/3)$，$4I+J_{\rm all}=4I+M^TM$（$M$ 首行全 1、其余为零）。上述路径模块 11 个声明 `#print axioms` 也仅有 `propext, Classical.choice, Quot.sound`。
* 一阶矩的闭性与局域化、$SU(4)$ 外幂化简、一般混合的排除、空间谱范数与两个 PSD 条件的等价换算、空满带具体分解、Fock 积分至单粒子路径的整体连接、Trotter 极限与电荷估计是本文的解析证明，不宣称已在 Lean 形式化。
