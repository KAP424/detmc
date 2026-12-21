# U–V–XYZ：八平方基准族与接口（v2）

本规范固定比较对象，不是实现完成或文献首创的声明。沿用 [第一阶段的约定和信任边界](research.md)。**只在下列八个独立的平方内**，固定类别 $c$ 的可行性等价于

$$
(c=0\ \lor\ t_\perp=0),\quad d_kJ_k\ge0\ (k=x,y,z),\quad V\le0,\quad
4|U|\le s-4V,\qquad s=\sum_k d_kJ_k .
$$

特别地，任意大的反铁磁交换也不能在这八个平方里抵消排斥 $V>0$ 的符号障碍。**这不是固定反线性对称性下所有保粒子数通道的必要条件。**

## Hamiltonian、反线性对称性与场

单粒子顺序 $(1↑,1↓,2↑,2↓)$。$n_\ell=\sum_\sigma n_{\ell\sigma}$，$N=n_1+n_2$，$L=n_1-n_2$，$D=\sum_\ell n_{\ell↑}n_{\ell↓}$，$M=n_1n_2$，$S_{\ell k}=c_\ell^\dagger\sigma_k c_\ell/2$；$\Sigma_k=S_{1k}+S_{2k}$，$\Delta_k=S_{1k}-S_{2k}$。每个 rung 的目标是**未平移**的

$$H_{\rm int}=U D+V M+\sum_k J_k S_{1k}S_{2k}.$$

动能为实的层及自旋无关空间矩阵（可含共同化学势），另加 $-t_\perp\tau_x\otimes I$。不假设半填充。沿用 [Rung.R、d 与 Compatible](../Detmc/RungSymmetry.lean)，$T_c=R_c K$，$K$ 为复共轭，$R_c\bar R_c=-I$：

| $c$ | $R_c$（层 ⊗ 自旋） | $(d_x,d_y,d_z)$ |
|---|---|---|
| 0 | $X\otimes iY$ | $(+,+,+)$ |
| 1 | $iY\otimes Z$ | $(+,-,-)$ |
| 2 | $iY\otimes I$ | $(-,+,-)$ |
| 3 | $iY\otimes X$ | $(-,-,+)$ |

四类都交换层投影，故 $n_1\leftrightarrow n_2$；自旋则 $S_{1k}\leftrightarrow -d_k S_{2k}$。实层间跃迁相容性为 $c=0$ 或 $t_\perp=0$。若 $t_\perp=0$，第二层统一 Pauli 旋转保持 $D,M$ 和上述层内动能，将 $J_k$ 变成 $d_kJ_k$；可行的异号轴在此意义下只是 $|J_k|$ 的换基，不能算新物理类。

基准分解指定为

$$H_{\rm dec}=\lambda N+\sum_k(A_k\Sigma_k^2-B_k\Delta_k^2)-C N^2+E L^2.$$

对厄米双线性算符 $O$ 和 **$H$ 中**的系数 $g$，标准实高斯 $x$ 配 $e^{zxO}$，要求 $z^2/2=-\delta\tau g$。$\delta\tau\ge0$ 时取 $z=\sqrt{2\delta\tau|g|}$ 乘以表中相位。由反线性，偶算符配实系数，奇算符配纯虚系数；$g=0$ 时关闭。`diff=false` 为和，`true` 为差。

| $O$ | 单粒子矩阵 | 奇偶值 | $g$ | 系数约束 | 非零时相位 |
|---|---|---|---|---|---|
| $\Sigma_k$ | $I\otimes\sigma_k/2$ | $-d_k$ | $A_k$ | $d_kA_k\ge0$ | $d_k=1$ 时 $i$，否则 $1$ |
| $\Delta_k$ | $Z\otimes\sigma_k/2$ | $d_k$ | $-B_k$ | $d_kB_k\ge0$ | $d_k=1$ 时 $1$，否则 $i$ |
| $N$ | $I_4$ | $+1$ | $-C$ | $C\ge0$ | $1$ |
| $L$ | $Z\otimes I$ | $-1$ | $E$ | $E\ge0$ | $i$ |

密度不含 $1/2$。格点提升后，修正对应生成元 $-\delta\tau\lambda I$，层间跃迁对应 $+\delta\tau t_\perp\tau_x\otimes I$。每个生成元与同一个 $T_c$ 相容，因此任意有序指数积 $B_{\rm path}$ 的 $p\det(I+B_{\rm path})$ 对 $p\ge0$ 是非负实数。逐平方 Gaussian 恒等式与该符号结论都不是有限步长下所有不对易平方合并后无 Trotter 误差的声明。

## 系数匹配与充要性

每层 $n_\ell^2=n_\ell+2n_{\ell↑}n_{\ell↓}$，$S_{\ell k}^2=n_\ell/4-n_{\ell↑}n_{\ell↓}/2$。不同层的这些偶算符对易，因此

$$N^2=N+2D+2M,\qquad L^2=N+2D-2M,\qquad
\Sigma_k^2,\Delta_k^2=N/4-D/2\ \pm 2S_{1k}S_{2k}.$$

记 $b=\sum_k(B_k-A_k)$。展开得 $N,D,M,S_{1k}S_{2k}$ 的系数依次为 $\lambda-b/4-C+E,\ b/2-2C+2E,\ -2(C+E),\ 2(A_k+B_k)$。这些系数必须分别匹配：一粒子扇区先固定 $N$ 项，同层双占据再固定 $D$ 项；两层各一粒子时 $M=I$，三个交换分别为 $\sigma_k\otimes\sigma_k/4$，与单位阵一起在迹内积下正交。反向代回即充分。故

$$
V=-2(C+E),\qquad U_s:=U+2(C-E),\qquad b=2U_s,\qquad
2(A_k+B_k)=J_k,\qquad \boxed{\lambda=U/2+2(C-E)}.
$$

亦即直接复用 [Cone.Fits](../Detmc/Cone.lean) 在 $U_s$ 的六平方约束；[Fock.decomposition](../Detmc/Fock.lean) 已含 $U_sN/2$，在其上只再加 $(C-E)N-CN^2+EL^2$。不可把 $\lambda$ 写死为 $U/2$，也不可重复加上 $U_s/2$。

**必要性。** $C,E\ge0$ 给出 $V\le0$。令 $q=2(E-C)$，则 $V\le q\le -V$，$U_s=U-q$。六平方要求逐轴 $d_kJ_k\ge0$ 且 $4|U-q|\le s$；由三角不等式 $4|U|\le s-4V$。

**充分性与确定性见证。** 取 $q$ 为 $U$ 到闭区间 $[V,-V]$ 的投影：

$$
q=\max(V,\min(U,-V)),\quad C=(-V-q)/4,\quad E=(-V+q)/4,\quad
U_s=U-q,\quad \lambda=U/2-q .
$$

于是 $C,E\ge0$，$|U_s|=\max(0,|U|+V)\le s/4$。若 $s>0$，取 $r=4U_s/s$；否则逐轴非负保证所有 $J_k=0$ 且 $U_s=0$，取 $r=0$，不作除法。两种情况均有 $|r|\le1$、$rs=4U_s$，故可取

$$A_k=(1-rd_k)J_k/4,\qquad B_k=(1+rd_k)J_k/4.$$

这只选了一个方便复现的见证，不要求所有见证都使用同一偏置；负证书排除的是约束内**所有实数** $A,B,C,E$，不是某次求解失败。

- $V=0$ 强制 $C=E=0$，可行域、偏置和修正完全回到六平方，**零切片没有扩区**。
- $J=0$ 时恰为 $V\le-|U|$；若又 $U=0$，任意 $V\le0$ 可用 $C=E=-V/4$，不产生修正。总预算 $s-4V=0$ 时，逐轴条件与 $V\le0$ 强制 $J=V=U=0$。
- 标准类各向同性 $J_k=J$ 时恰为 $J\ge0, V\le0, 4|U|\le3J-4V$。$U\ge0$ 时预算亦即 $4(U+V)\le3J$，**仍须**保留前两个条件。

## 固定测试点

记标量 $J,A,B$ 为三轴重复值，未注明 $t_\perp$ 时为零；表中类别是完整通过集合。正例的系数采用上述投影构造。

| $U$ | $V$ | $J$ | $t_\perp$ | 通过类别 | 核对内容 |
|---:|---:|---|---:|---|---|
| 3 | 0 | 4 | 1/2 | 0 | $A=0,B=2,C=E=0,\lambda=3/2$，与旧边界一致 |
| 0 | 0 | 0 | 0 | 全部 | 全零，无除零 |
| 0 | −1 | 0 | 0 | 全部 | $A=B=0,C=E=1/4,\lambda=0$ |
| 1 | −1 | 0 | 0 | 全部 | $C=0,E=1/2,\lambda=-1/2$，只开密度差 |
| −1 | −1 | 0 | 0 | 全部 | $C=1/2,E=0,\lambda=1/2$，只开密度和 |
| 2 | −1 | 0 | 0 | 无 | 纯密度超预算 |
| 1/2 | −1 | 1 | 0 | 0 | 八通道全开，$A=B=1/4,C=1/8,E=3/8,\lambda=-1/4$ |
| 7/4 | −1 | 1 | 0 | 0 | $A=0,B=1/2,C=0,E=1/2,\lambda=-1/8$；改为 $U=2$ 则无解 |
| 1 | 1 | 4 | 0 | 无 | 类 0 满足预算但 $V>0$ |
| 2 | −1 | $(2,-1,-1)$ | 0 | 1 | $A=(0,-1/2,-1/2), B=(1,0,0), C=0,E=1/2,\lambda=0$；改为 $t_\perp=1$ 则无解 |
| 0 | −1 | $(1,0,0)$ | 0 | 0、1 | 零轴不强制选择唯一类别 |

破坏性测试应分别改错非零修正、密度平方符号、奇场相位；其中相位错误不能只靠 Hamiltonian 重写发现，还应查逐生成元的反线性相容性。数字误差不等同于反例证明。

## 接口与文件分工

以下为跨模块约定；声明目标不是已运行的构建报告。旧接口保持原样。Lean 新声明置于 `DQMC.UVJ`，`Axes := DQMC.Cone.Axes`，`c : Fin 4`，`J A B d : Axes`，其余标量为 `ℝ`，`t` 表示 `t_perp`。

```lean
-- Detmc/UVJCone.lean；约定参数次序与字段
spinU U C E := U + 2 * (C - E)
Fits d U V J A B C E  -- structure : Prop
  spin        : Cone.Fits d (spinU U C E) J A B
  density     : -2 * (C + E) = V
  sum_nonneg  : 0 ≤ C
  diff_nonneg : 0 ≤ E
Region d U V J := (∀ k, 0 ≤ d k * J k) ∧ V ≤ 0 ∧ 4 * |U| ≤ (∑ k, d k * J k) - 4 * V
Witness c U V t J A B C E := Rung.Compatible c t ∧ Fits (Rung.d c) U V J A B C E
witness_iff (c) (U V t) (J) : (∃ A B C E, Witness c U V t J A B C E) ↔
  Rung.Compatible c t ∧ Region (Rung.d c) U V J
-- Detmc/UVJOperators.lean；不依赖 UVJCone
numberShift U C E := U / 2 + 2 * (C - E)
interaction U V J : Fock.Op
decomposition U A B C E : Fock.Op
-- Detmc/UVJCertificate.lean
Certified c U V t J A B C E : Prop
Witness.sound (h : Witness c U V t J A B C E) : Certified c U V t J A B C E
```

- **cone**：`UVJCone` 证明实数域充要性、退化与 $V=0$ 对照。**operators**：`UVJOperators` 先以原 `Cone.Fits d (U+2*(C-E)) J A B` 或等价前提独立证明局域重写、密度相位、HS 与格点传播；`UVJCertificate` 再组装语义，接入 `Detmc.lean` 和 `Audit.lean`。
- **solver**：`signfree/uvj.py` 与 `Tests/test_uvj.py` 负责精确搜索。输入如 `{"U":"7/4","V":-1,"J":[1,1,1],"t_perp":"1/2"}`。`U,J` 必填，`J` 也可为标量，`t_perp` 默认 0；只要显式给出 `V`（含 0）就走 v2，省略则保持 v1。沿用精确数规则，拒绝布尔、重复或未知键和错长数组。
- **solver**：`signfree/__main__.py`、`uvj_certificate.py`、`Tests/test_uvj_certificate.py`、`examples/uvj/` 和 `README.md` 负责 CLI、证书、示例与说明。v2 输出 `ansatz: "rung-spin-density-squares-v2"`，`model` 含 `U,V,J,t_perp`，`status` 为 `witness` 或 `outside_this_ansatz`，保留 `lean` 及四行 `classes`（`c,R,d,violations`）。正例行含 `A,B,C,E,number_shift,sum_field,difference_field,density_sum_field,density_difference_field`；相位值为 `off/real/imaginary`，模型及见证实数用精确分数字符串。仅有解时在根重复确定性构造的 `number_shift` 并给 `representative_J`。负行列出违反的动能、逐轴、$V$ 或预算条件，不伪造系数。`--numeric` 只给正行添加独立核验；`--check` 由 Lean 检验四类闭命题、审计公理，不能用浮点容差代替。
- **explorer**：`signfree/uvj_oracle.py` 公开 `check_channel(u, v, j, t_perp, d, a, b, c, e, number_shift, *, seed=17, samples=16, slices=4, dt=0.125, ...)`，这里小写 `c,e` 是非负密度系数，类别由 `d` 标识；独立 CAR 核验和 `Tests/test_uvj_oracle.py` 不以搜索函数作参照。`experiments/uvj_gram.py` 与 `docs/uvj-gram.md` 另列更一般的同奇偶 Gram/Fierz 探索；候选、精确重构与 Lean 证明分开标记，不改变本基准的含义。
- **theory / reviewer**：分别另作 `docs/uvj-literature.md` 原文对照及 `docs/uvj-verification.md` 独立验收。物理动机、局部换基、Lean 证明的具体命题与尚未形式化的桥接须明确区分。
