import Mathlib
import NoSignProblem

set_option maxRecDepth 8000

open Matrix
open DQMC

set_option maxRecDepth 4000 in

/-- mulVec 与逐项共轭交换。 -/
theorem mulVec_star {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (w : n → ℂ) :
    (fun i => starRingEnd ℂ ((M *ᵥ w) i))
      = (M.map (starRingEnd ℂ)) *ᵥ (fun i => starRingEnd ℂ (w i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- **定理 7.1（反线性合性 ⇒ 维数偶）**
有限维 ℂ-空间 K 上存在反线性 T（T² = −1）⇒ `finrank ℂ K` 为偶数。
这是把 Kramers 对称翻译成「特征值偶重数」的最后数学引擎：
对广义特征空间 K（T 不变、T² = −1）应用本定理，
再经 Mathlib 的 `finrank (maxGenEigenspace) = charpoly.rootMultiplicity`
即得实根的代数重数为偶。
证明：取基底 b，M := T 的系数矩阵（T (b j) = ∑ i, M i j • b i）。
半线性给出 T v 的坐标 = M *ᵥ conjᵥ(坐标 v)；T² = −1 给出
(M M̄) *ᵥ w = −w 对所有坐标 w ⇒ M M̄ = −diag(−1) ⇒
kramers_card_even（定理 2.1）⇒ 基数偶 = 维数偶。 -/
theorem even_finrank_of_antilinear {K : Type*} [AddCommGroup K] [Module ℂ K]
    [Module.Finite ℂ K] (T : K →ₛₗ[starRingEnd ℂ] K)
    (hT2 : ∀ x, T (T x) = -x) :
    Even (Module.finrank ℂ K) := by
  classical
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ K)) ℂ K) :=
    ⟨Module.finBasis ℂ K⟩
  set M : Matrix (Fin (Module.finrank ℂ K)) (Fin (Module.finrank ℂ K)) ℂ :=
    fun i j => b.equivFun (T (b j)) i with hM
  -- (i) 半线性：T v 的坐标 = M *ᵥ conjᵥ(坐标 v)
  have hrepr : ∀ v : K,
      b.equivFun (T v) = M *ᵥ (fun j => starRingEnd ℂ (b.equivFun v j)) := by
    intro v
    have hsum : T v = ∑ j, starRingEnd ℂ (b.equivFun v j) • T (b j) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => T.map_smulₛₗ _ _
    have hTb : ∀ j, T (b j) = ∑ i, M i j • b i := by
      intro j
      rw [← b.sum_repr (T (b j))]
      simp only [hM, Module.Basis.equivFun_apply]
    rw [hsum]
    simp only [hTb, Finset.smul_sum, smul_smul]
    simp only [← Module.Basis.equivFun_symm_apply, b.equivFun.apply_symm_apply,
      map_sum, map_smul, b.equivFun.apply_symm_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    funext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ =>
      mul_comm (starRingEnd ℂ (b.equivFun v x)) (M i x)
  -- (ii) T² = −1 ⇒ (M M̄) *ᵥ w = −w 对所有坐标 w
  have hvec : ∀ w : Fin (Module.finrank ℂ K) → ℂ,
      (M * M.map (starRingEnd ℂ)) *ᵥ w = -w := by
    intro w
    obtain ⟨v, rfl⟩ := b.equivFun.surjective w
    have h1 := hrepr v
    have h2 := hrepr (T v)
    rw [← mulVec_mulVec]
    conv_lhs => rw [show b.equivFun v = (fun i => starRingEnd ℂ (starRingEnd ℂ (b.equivFun v i))) from
      funext fun i => (conj_conj' (b.equivFun v i)).symm,
      ← mulVec_star, ← h1, ← h2]
    rw [hT2 v, map_neg]
  -- (iii) 从 ∀ w 到矩阵等式（取 w = 单位向量 single j 1 逐项测试）
  have hMM : M * M.map (starRingEnd ℂ) = Matrix.diagonal fun _ => (-1 : ℂ) := by
    ext i j
    have hs := congrFun (hvec (Pi.single j 1)) i
    rw [Matrix.mulVec_apply, dotProduct_single_one, Matrix.row_apply, Pi.neg_apply,
      Pi.single_apply] at hs
    rw [Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [if_pos hij] at hs ⊢
      exact hs
    · rw [if_neg hij] at hs ⊢
      rw [neg_zero] at hs
      exact hs
  -- (iv) 引理 2.1 ⇒ 基数偶 = 维数偶
  rw [Module.finrank_eq_card_basis b]
  exact kramers_card_even M hMM

#print axioms even_finrank_of_antilinear
#print axioms mulVec_star
