import Mathlib

/-!
# 行列式蒙特卡洛的无符号问题 · Level 1

在 determinant quantum Monte Carlo（DQMC / AFQMC）中，费米子系统的
Monte Carlo 权重含有 `det B`，这里 B 代表 `I + 有序单粒子传播积`。
「符号问题」= `det B` 可能取负值或复数值，导致重要性采样失败。

本文件形式化第一批对称性引理（时间反演 T² = +1，自旋无情形）：

* 引理 1.1  行列式与复共轭交换：`det(M.map conj) = conj(det M)`
* 引理 1.2  若传播矩阵矩阵元满足 `B = conj B`（即 B 是实矩阵的复化），
  则 `det B` 为实数 ⇒ Monte Carlo 权重没有复相位问题。
-/

open Matrix

namespace DQMC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **引理 1.1**：复共轭是环同态，行列式与之交换。 -/
theorem det_map_conj (M : Matrix n n ℂ) :
    (M.map fun x => star x).det = star M.det := by
  have h : M.map (fun x => star x) = (starRingEnd ℂ).mapMatrix M := by
    ext i j
    simp
  rw [h, ← RingHom.map_det (starRingEnd ℂ) M]
  simp

/-- **引理 1.2（T² = +1 ⇒ 权重实数）**：若传播矩阵在复共轭下不变，
则 `det B = conj (det B)`，即权重为实数。 -/
theorem det_eq_conj_of_star_self (M : Matrix n n ℂ)
    (hM : ∀ i j, M i j = star (M i j)) : M.det = star M.det := by
  have hMap : M.map (fun x => star x) = M := by
    ext i j
    simpa using (hM i j).symm
  calc M.det
      = (M.map fun x => star x).det := by rw [hMap]
    _ = star M.det := det_map_conj M

/-- **推论 1.3（无相位问题）**：T² = +1 对称时，Monte Carlo 权重
`det B` 的虚部为零，即权重是实数。 -/
theorem det_im_eq_zero_of_star_self (M : Matrix n n ℂ)
    (hM : ∀ i j, M i j = star (M i j)) : (M.det).im = 0 := by
  have h := det_eq_conj_of_star_self M hM
  have h2 : (M.det).im = (star M.det).im := by
    conv_lhs => rw [h]
  have h3 : (star M.det).im = -(M.det).im := by
    have h2' : star M.det = (starRingEnd ℂ) M.det := rfl
    rw [h2', Complex.conj_im]
  rw [h2, h3]
  linarith

/-- 辅助引理：`z · conj z = |z|²`（复数形式）。
物理读法：一个数与自己复共轭的乘积是非负实数。 -/
theorem mul_star (z : ℂ) : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
  simp [Complex.mul_conj]

/-- `mul_star` 的 `starRingEnd` 形式（与半线性映射引出的项匹配）。 -/
theorem mul_star' (z : ℂ) : z * starRingEnd ℂ z = ((Complex.normSq z : ℝ) : ℂ) :=
  mul_star z

/-- **定理 2.1（Kramers 简并 · 核心代数事实）**：若传播矩阵满足
`M · M̄ = −𝟙`（物理上等价于存在平方为 −1 的反酉时间反演对称 T），
则空间维数 `Fintype.card n` 必为偶数。

证明思路：两边取行列式得 `det M · conj(det M) = (−1)^d`。
左边是 `|det M|² > 0`（`M M̄ = −𝟙` 使 M 可逆），
而奇数维时右边为 −1 < 0，矛盾。∎

须将此结论应用于每个实根的广义特征空间，而非只看总维数。
完整证明见 `Detmc.Kramers` 的 `kramers_det`。 -/
theorem kramers_card_even (M : Matrix n n ℂ)
    (hMM : M * M.map (fun x => star x) = Matrix.diagonal fun _ => (-1 : ℂ)) :
    Even (Fintype.card n) := by
  -- 1) 行列式恒等式：(−1)^d = det M · conj (det M)
  have h1 : (M * M.map (fun x => star x)).det
      = M.det * (M.map fun x => star x).det := Matrix.det_mul M _
  rw [hMM, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    det_map_conj M] at h1
  -- 2) det M ≠ 0 ⇒ |det M|² > 0
  have hns : Complex.normSq M.det ≠ 0 := by
    intro h
    have h2 : ((-1 : ℂ) ^ (Fintype.card n) : ℂ) = 0 := by
      rw [h1, mul_star, h, Complex.ofReal_zero]
    exact pow_ne_zero _ (by norm_num) h2
  have hpos : 0 < Complex.normSq M.det :=
    Complex.normSq_pos.mpr (fun h0 => hns (Complex.normSq_eq_zero.mpr h0))
  -- 3) 取实部：normSq (det M) = (−1)^d（实数等式）
  have hre2 : ((-1 : ℂ) ^ (Fintype.card n)).re = (-1 : ℝ) ^ (Fintype.card n) := by
    have hof : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by simp
    rw [hof, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1c : ((Complex.normSq M.det : ℝ) : ℂ) = (-1 : ℂ) ^ (Fintype.card n) := by
    rw [← mul_star, ← h1]
  have hreal : Complex.normSq M.det = (-1 : ℝ) ^ (Fintype.card n) := by
    have h3 := congrArg Complex.re h1c
    rwa [Complex.ofReal_re, hre2] at h3
  -- 4) 奇偶判定：(−1)^d > 0 排除奇数维
  rcases Nat.even_or_odd (Fintype.card n) with he | ho
  · exact he
  · exfalso
    rw [ho.neg_one_pow] at hreal
    rw [hreal] at hpos
    norm_num at hpos

/-- **推论 2.2（对称变换的矩阵可逆）**：`M M̄ = −𝟙` ⇒ `det M ≠ 0`。
这里 M 是反线性变换的矩阵部分，不是权重矩阵；Kramers 对称允许零权重。 -/
theorem det_ne_zero_of_kramers (M : Matrix n n ℂ)
    (hMM : M * M.map (fun x => star x) = Matrix.diagonal fun _ => (-1 : ℂ)) :
    M.det ≠ 0 := by
  have h1 : (M * M.map (fun x => star x)).det
      = M.det * (M.map fun x => star x).det := Matrix.det_mul M _
  rw [hMM, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    det_map_conj M] at h1
  intro h0
  rw [h0, zero_mul] at h1
  exact pow_ne_zero _ (by norm_num) h1

/-! ### 最小实例：2×2 Kramers 块

任何具有 T² = −1 反酉对称的最小不变子空间就是下面这个块
（Kramers 对 {v, Tv} 张成的子空间）。它的行列式恒为
`|a|² + |b|² ≥ 0` —— 这是无符号问题最原始的形态。 -/

/-- **定理 2.3（Kramers 块的行列式）**：`det !![a, b; −b̄, ā] = |a|² + |b|²`。 -/
theorem det_kramers_block (a b : ℂ) :
    Matrix.det !![a, b; -star b, star a]
      = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, mul_star, mul_star,
    ← Complex.ofReal_add]

/-- **推论 2.4（2×2 无符号问题）**：Kramers 块的行列式实部非负 ——
这个最小系统永远没有符号问题。

（ℂ 在 Mathlib 中无序关系，`≤` 只能对实数用；由于 2.3 已证该行列式
是实数的嵌入，这里用 `.re` 表述「非负」——这正是符号问题的数学本质：
复权重只有取实/相位可言。） -/
theorem det_kramers_block_nonneg (a b : ℂ) :
    0 ≤ (Matrix.det !![a, b; -star b, star a]).re := by
  rw [det_kramers_block, Complex.ofReal_re]
  exact add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)

/-! ## Level 3 · Kramers 配对（basis-free）

把时间反演 T 形式化为 **半线性映射** `V →ₛₗ[starRingEnd ℂ] V`：
`T (c • v) = conj c • T v`。物理里 T = U·K（酉算子 × 复共轭），
T² = −1 对应自旋 ½（Kramers）。 -/

section KramersPairing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **定理 3.1（Kramers 配对）**：B 是 ℂ-线性算子，T 是与 B 交换的
反线性算子且 T² = −1。若 Bv = λ·v（v ≠ 0），则
1. `B(Tv) = λ̄ · Tv` —— Tv 是共轭特征值 λ̄ 的特征向量；
2. `Tv ≠ 0`（T 可逆）；
3. `Tv ∉ span{v}`（{v, Tv} 复线性无关）。

物理含义：每个特征向量都有一个独立的时间反演伙伴，特征值
λ, λ̄ 成对 —— 这就是 Kramers 简并，自旋 ½ 系统无符号问题的根源。 -/
theorem kramers_pair (B : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V)
    (hTB : T.comp B = B.comp T) (hT2 : ∀ x, T (T x) = -x)
    (v : V) (hv0 : v ≠ 0) (lam : ℂ) (hv : B v = lam • v) :
    B (T v) = (starRingEnd ℂ lam) • (T v)
      ∧ T v ≠ 0
      ∧ ∀ c : ℂ, T v ≠ c • v := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1) 交换性 + 半线性 ⇒ 共轭特征值
    have h5 : T (B v) = B (T v) := by
      have h6 := DFunLike.congr_fun hTB v
      simpa [LinearMap.comp_apply] using h6
    rw [← h5, hv, T.map_smulₛₗ]
  · -- 2) T² = −1 ⇒ T 可逆 ⇒ Tv ≠ 0
    intro h0
    apply hv0
    have h6 := hT2 v
    rw [h0, map_zero] at h6
    exact neg_eq_zero.mp h6.symm
  · -- 3) 若 Tv = c·v 则 |c|² = −1，与 |c|² ≥ 0 矛盾
    intro c hc
    have h4 : T (T v) = (starRingEnd ℂ c * c) • v := by
      conv_lhs => rw [hc]
      rw [T.map_smulₛₗ, hc, smul_smul]
    rw [hT2 v] at h4
    rw [← neg_one_smul (R := ℂ)] at h4
    have hkc : starRingEnd ℂ c * c = ((Complex.normSq c : ℝ) : ℂ) := by
      rw [mul_comm, mul_star']
    have h8 : ((-1 : ℂ) - starRingEnd ℂ c * c) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h4
    rw [hkc] at h8
    rcases eq_or_ne ((-1 : ℂ) - ((Complex.normSq c : ℝ) : ℂ)) 0 with hz | hz
    · have h10 := congrArg Complex.re hz
      simp at h10
      linarith [Complex.normSq_nonneg c]
    · have hv1 : v = ((-1 : ℂ) - ((Complex.normSq c : ℝ) : ℂ))⁻¹ •
          (((-1 : ℂ) - ((Complex.normSq c : ℝ) : ℂ)) • v) := by
        rw [inv_smul_smul₀ hz]
      rw [h8, smul_zero] at hv1
      exact hv0 hv1

/-- **定理 3.2（T²=−1 对称 ⇒ 权重为实数）**
若存在可逆矩阵 U 使 `U · B̄ = B · U`（B 与其复共轭相似 ——
这是反酉对称 T = U·K 与 B 交换 `TB = BT` 的矩阵形式：
两边右乘 K 得 `U B̄ = B U`），则 `det B = conj(det B)`，
即 Monte Carlo 权重为实数。

证明：两边取行列式得 `det U · det B̄ = det B · det U`，
可逆性消去 `det U`，再用引理 1.1（行列式与共轭交换）。 -/
theorem det_eq_conj_det_of_commute (U B : Matrix n n ℂ)
    (hU0 : U.det ≠ 0)
    (hUB : U * B.map (fun x => star x) = B * U) :
    B.det = star B.det := by
  have h1 : U.det * (B.map (fun x => star x)).det = B.det * U.det := by
    rw [← Matrix.det_mul, hUB, Matrix.det_mul]
  rw [mul_comm B.det U.det] at h1
  have h2 := mul_left_cancel₀ hU0 h1
  rw [det_map_conj B] at h2
  exact h2.symm

/-- **定理 3.3（特征多项式与共轭交换）**
`(B̄).charpoly = (B.charpoly).map conj`：特征多项式逐系数共轭。
证明：charmatrix 的元素是 `X − C(B i j)`，共轭环同态逐项作用后
恰是 `charmatrix B̄` 的元素；行列式与环同态交换（引理 1.1 的多项式版）。 -/
theorem charpoly_conj (B : Matrix n n ℂ) :
    (B.map (fun x => star x)).charpoly
      = Polynomial.map (starRingEnd ℂ) B.charpoly := by
  have hmapX : ∀ g : ℂ →+* ℂ, (Polynomial.mapRingHom g) Polynomial.X = Polynomial.X := by
    intro g
    rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
  have hmapC : ∀ (g : ℂ →+* ℂ) (z : ℂ), (Polynomial.mapRingHom g) (Polynomial.C z)
      = Polynomial.C (g z) := by
    intro g z
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  have hcm : Matrix.charmatrix (B.map (fun x => star x))
      = (Polynomial.mapRingHom (starRingEnd ℂ)).mapMatrix (Matrix.charmatrix B) := by
    ext i j
    by_cases hi : i = j
    · subst hi
      simp only [Matrix.charmatrix_apply_eq, RingHom.mapMatrix_apply, Matrix.map_apply,
        map_sub, hmapX, hmapC, Complex.star_def]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hi, RingHom.mapMatrix_apply,
        Matrix.map_apply, map_neg, hmapC, Complex.star_def]
  simp only [Matrix.charpoly]
  rw [hcm, ← Polynomial.coe_mapRingHom, RingHom.map_det]

/-- 共轭合性：conj (conj z) = z（starRingEnd 形式）。 -/
theorem conj_conj' (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z := by
  rw [← Complex.star_def]
  exact star_star z

/-- `starRingEnd ℂ`（即复共轭）是单射。 -/
theorem starRingEnd_injective : Function.Injective (starRingEnd ℂ) := by
  intro x y hxy
  have h2 : starRingEnd ℂ (starRingEnd ℂ x) = starRingEnd ℂ (starRingEnd ℂ y) :=
    congrArg (starRingEnd ℂ) hxy
  rw [conj_conj' x, conj_conj' y] at h2
  exact h2

/-- **定理 4.1（配对多重集 ⇒ 乘积实部非负）**
设多重集 s ⊆ ℂ 满足：(i) 共轭配对 `count (conj z) s = count z s`；
(ii) 实元素计数为偶。则 `(prod s).re ≥ 0`。

这是无符号问题的最后引擎：`det B = charpoly B 的根之积`，
根多重集由 `charpoly_conj` 给出 (i)、由 Kramers 配对给出 (ii)。
证明：对基数归纳。取元素 a：实则删两个 a（a·a = ↑(r²) ≥ 0）；
非实则删 a 与 conj a 一对（a·conj a = |a|² ≥ 0）；两个不变量保持。 -/
theorem prod_re_nonneg_of_paired (s : Multiset ℂ)
    (hp : ∀ z, Multiset.count (starRingEnd ℂ z) s = Multiset.count z s)
    (he : ∀ z, starRingEnd ℂ z = z → Even (Multiset.count z s)) :
    0 ≤ (Multiset.prod s).re := by
  have main : ∀ k : ℕ, ∀ s : Multiset ℂ, Multiset.card s ≤ k →
      (∀ z, Multiset.count (starRingEnd ℂ z) s = Multiset.count z s) →
      (∀ z, starRingEnd ℂ z = z → Even (Multiset.count z s)) →
      0 ≤ (Multiset.prod s).re := by
    intro k
    induction k with
    | zero =>
      intro s hcard _ _
      rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
      simp [Multiset.prod_zero]
    | succ k ih =>
      intro s hcard hp he
      rcases eq_or_ne s 0 with h0 | h0
      · rw [h0]; simp [Multiset.prod_zero]
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      rcases eq_or_ne (starRingEnd ℂ a) a with hreal | hreal
      · -- 实元素 a：count a s 偶 ⇒ ≥ 2，删去两个 a
        obtain ⟨m, hm⟩ := he a hreal
        have hc1 : Multiset.count a s = Multiset.count a t + 1 := by
          rw [ht, Multiset.count_cons, if_pos rfl]
        have h1t : 1 ≤ Multiset.count a t := by omega
        obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem
          (Multiset.one_le_count_iff_mem.mp h1t)
        have hcardu : Multiset.card u ≤ k := by
          have hc2 : Multiset.card s = Multiset.card u + 2 := by
            rw [ht, hu]; simp [Multiset.card_cons]
          omega
        have hp2 : ∀ z, Multiset.count (starRingEnd ℂ z) u = Multiset.count z u := by
          intro z
          by_cases hza : z = a
          · subst hza
            rw [hreal]
          · have h1 : Multiset.count z s = Multiset.count z u := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
              rw [if_neg hza]
              omega
            have hz2 : starRingEnd ℂ z ≠ a := fun h =>
              hza (by rw [← hreal] at h; exact starRingEnd_injective h)
            have h2 : Multiset.count (starRingEnd ℂ z) s
                = Multiset.count (starRingEnd ℂ z) u := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
              rw [if_neg hz2]
              omega
            rw [← h1, ← h2, hp z]
        have he2 : ∀ z, starRingEnd ℂ z = z → Even (Multiset.count z u) := by
          intro z hzz
          by_cases hza : z = a
          · obtain ⟨m, hm⟩ := he z hzz
            have h1 : Multiset.count z s = Multiset.count z u + 1 + 1 := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons, if_pos hza]
            rw [hm] at h1
            exact ⟨m - 1, by omega⟩
          · have h1 : Multiset.count z s = Multiset.count z u := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons, if_neg hza]
              omega
            rw [← h1]
            exact he z hzz
        obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hreal
        rw [ht, hu, Multiset.prod_cons, Multiset.prod_cons, hr, ← mul_assoc,
          ← Complex.ofReal_mul, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
        exact mul_nonneg (mul_self_nonneg r) (ih u hcardu hp2 he2)
      · -- 非实元素 a：conj a ≠ a 也在 s 中，删去一对
        have hpa : Multiset.count (starRingEnd ℂ a) s = Multiset.count a s := hp a
        have hca : 1 ≤ Multiset.count a s := Multiset.one_le_count_iff_mem.mpr ha
        have h1t : 1 ≤ Multiset.count (starRingEnd ℂ a) t := by
          have hcst : Multiset.count (starRingEnd ℂ a) s
              = Multiset.count (starRingEnd ℂ a) t
              + (if starRingEnd ℂ a = a then 1 else 0) := by
            rw [ht, Multiset.count_cons]
          rw [if_neg hreal] at hcst
          omega
        obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem
          (Multiset.one_le_count_iff_mem.mp h1t)
        have hcardu : Multiset.card u ≤ k := by
          have hc2 : Multiset.card s = Multiset.card u + 2 := by
            rw [ht, hu]; simp [Multiset.card_cons]
          omega
        have hp2 : ∀ z, Multiset.count (starRingEnd ℂ z) u = Multiset.count z u := by
          intro z
          by_cases hza : z = a
          · rw [hza]
            have h1 : Multiset.count (starRingEnd ℂ a) s
                = Multiset.count (starRingEnd ℂ a) u + 1 := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
              rw [if_neg hreal, if_pos rfl]
            have h2 : Multiset.count a s = Multiset.count a u + 1 := by
              rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
              rw [if_pos rfl, if_neg (fun h => hreal h.symm)]
            omega
          · by_cases hzsa : z = starRingEnd ℂ a
            · subst hzsa
              rw [conj_conj' a]
              have h1 : Multiset.count a s = Multiset.count a u + 1 := by
                rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
                rw [if_pos rfl, if_neg (fun h => hreal h.symm)]
              have h2 : Multiset.count (starRingEnd ℂ a) s
                  = Multiset.count (starRingEnd ℂ a) u + 1 := by
                rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
                rw [if_neg hreal, if_pos rfl]
              omega
            · have hz2a : starRingEnd ℂ z ≠ a := fun h =>
                hzsa (by rw [← conj_conj' z, h])
              have hz2sa : starRingEnd ℂ z ≠ starRingEnd ℂ a := fun h =>
                hza (starRingEnd_injective h)
              have h1 : Multiset.count z s = Multiset.count z u := by
                rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
                rw [if_neg hza, if_neg hzsa]
                omega
              have h2 : Multiset.count (starRingEnd ℂ z) s
                  = Multiset.count (starRingEnd ℂ z) u := by
                rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
                rw [if_neg hz2a, if_neg hz2sa]
                omega
              rw [← h1, ← h2, hp z]
        have he2 : ∀ z, starRingEnd ℂ z = z → Even (Multiset.count z u) := by
          intro z hzz
          have hza : z ≠ a := fun h => hreal (by rw [← h]; exact hzz)
          have hzsa : z ≠ starRingEnd ℂ a := fun h =>
            hreal (by
              have hst : starRingEnd ℂ z = starRingEnd ℂ (starRingEnd ℂ a) := by
                rw [h]
              rw [h.symm, hzz.symm, hst, conj_conj' a])
          have h1 : Multiset.count z s = Multiset.count z u := by
            rw [ht, hu, Multiset.count_cons, Multiset.count_cons]
            rw [if_neg hza, if_neg hzsa]
            omega
          rw [← h1]
          exact he z hzz
        rw [ht, hu, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, mul_star',
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (Complex.normSq_nonneg a) (ih u hcardu hp2 he2)
  exact main (Multiset.card s) s (Nat.le_refl _) hp he

/-- **定理 5.1（根多重集的共轭配对）**
若 p : ℂ[X] 的根多重集共轭稳定（`p.roots.map conj = p.roots`），
则计数配对：`count (conj z) p.roots = count z p.roots`。 -/
theorem roots_count_conj {p : Polynomial ℂ}
    (hmap : (Polynomial.roots p).map (starRingEnd ℂ) = Polynomial.roots p)
    (z : ℂ) :
    Multiset.count (starRingEnd ℂ z) (Polynomial.roots p)
      = Multiset.count z (Polynomial.roots p) := by
  conv_lhs => rw [← hmap]
  by_cases hz : z ∈ Polynomial.roots p
  · exact Multiset.count_map_eq_count (starRingEnd ℂ) (Polynomial.roots p)
      (fun x _ y _ h => starRingEnd_injective h) z hz
  · rw [Multiset.count_eq_zero.mpr hz, Multiset.count_eq_zero]
    intro hmem
    rw [Multiset.mem_map] at hmem
    obtain ⟨w, hw, hcw⟩ := hmem
    have hwz : w = z := starRingEnd_injective hcw
    rw [hwz] at hw
    exact hz hw

/-- **定理 5.2（Kramers 对称 ⇒ 根多重集共轭稳定）**
若 U 可逆且 `U · B̄ = B · U`（T = U·K 与 B 交换的矩阵形式），
则 charpoly B 的根多重集共轭稳定：这是 4.1 引擎的条件 (i)。 -/
theorem charpoly_roots_conj (B : Matrix n n ℂ) (U : Matrix n n ℂ)
    (hU0 : U.det ≠ 0) (hUB : U * B.map (fun x => star x) = B * U) :
    B.charpoly.roots.map (starRingEnd ℂ) = B.charpoly.roots := by
  have hpe : B.charpoly = Polynomial.map (starRingEnd ℂ) B.charpoly :=
    (charpoly_eq_of_mul_eq_mul hU0 hUB.symm).trans (charpoly_conj B)
  have hm : B.charpoly.Monic := Matrix.charpoly_monic B
  have hs : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hcard : B.charpoly.roots.card = B.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hs
  have hmap : B.charpoly.roots.map (starRingEnd ℂ)
      = (Polynomial.map (starRingEnd ℂ) B.charpoly).roots :=
    Polynomial.Monic.roots_map_of_card_eq_natDegree hm (starRingEnd ℂ) hcard
  rw [hmap, ← hpe]

/-- **定理 6.1（无符号问题 · 主组装）**
Kramers 型对称（U 可逆、`U B̄ = B U`、`U Ū = −𝟙`）加上实根偶计数（条件 ii），
则 DQMC 权重实部非负：`(det B).re ≥ 0`。

组装链：
* `det B = charpoly B 的根之积`（Mathlib，ℂ 代数闭）；
* 根多重集满足配对 (i)：`charpoly_roots_conj`（定理 5.2）；
* 根多重集满足偶实计数 (ii)：假设 —— 它来自 T² = −1 经广义特征空间的提升
  （Mathlib 已有桥接 `finrank (maxGenEigenspace) = charpoly.rootMultiplicity`，
  连接见 `Detmc.Kramers` 中的 `even_real_root`）；
* 定理 4.1：配对 + 偶实 ⇒ 乘积实部 ≥ 0。

注：`hT2`（T² = −1）在本定理中尚未直接进入证明 —— 它正是条件 (ii) 的
物理来源，已在 `kramers_card_even`（维数偶）与 `kramers_pair`（特征向量
成对）中形式化其两个核心侧面。 -/
theorem det_re_nonneg_of_kramers (B U : Matrix n n ℂ)
    (hU0 : U.det ≠ 0)
    (hUB : U * B.map (fun x => star x) = B * U)
    (hT2 : U * U.map (fun x => star x) = Matrix.diagonal fun _ => (-1 : ℂ))
    (he : ∀ z, starRingEnd ℂ z = z → Even (Multiset.count z B.charpoly.roots)) :
    0 ≤ (B.det).re := by
  have hprod : B.det = (Matrix.charpoly B).roots.prod :=
    Matrix.det_eq_prod_roots_charpoly B
  rw [hprod]
  exact prod_re_nonneg_of_paired (Polynomial.roots (Matrix.charpoly B))
    (fun z => roots_count_conj (charpoly_roots_conj B U hU0 hUB) z) he

end KramersPairing

end DQMC

-- 公理背书（呼应 openai/math 的核验方式）：以下两条应只依赖
-- `propext`、`Classical.choice`、`Quot.sound` 三条标准公理。
-- Lean 内核已机械检查：不需要相信任何人的推导，只需要相信这三条公理。
#print axioms DQMC.det_map_conj
#print axioms DQMC.det_eq_conj_of_star_self
#print axioms DQMC.det_im_eq_zero_of_star_self
#print axioms DQMC.mul_star
#print axioms DQMC.kramers_card_even
#print axioms DQMC.det_ne_zero_of_kramers
#print axioms DQMC.det_kramers_block
#print axioms DQMC.det_kramers_block_nonneg
#print axioms DQMC.kramers_pair
#print axioms DQMC.det_eq_conj_det_of_commute
#print axioms DQMC.charpoly_conj
#print axioms DQMC.conj_conj'
#print axioms DQMC.starRingEnd_injective
#print axioms DQMC.prod_re_nonneg_of_paired
#print axioms DQMC.roots_count_conj
#print axioms DQMC.charpoly_roots_conj
#print axioms DQMC.det_re_nonneg_of_kramers
