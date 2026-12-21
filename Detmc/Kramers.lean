import NoSignProblem

/-!
# Removing the even-multiplicity hypothesis

The product of imaginary-time propagators need not be normal or diagonalizable.
Restrict the anti-linear map to each *generalized* real eigenspace before counting.
The proof needs only `T² = -1`, not a choice of inner product.
-/

open Matrix

namespace DQMC

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private theorem diag_neg : (diagonal (fun _ : n => (-1 : ℂ))) = -1 := by
  rw [← diagonal_neg, diagonal_one]

omit [DecidableEq n] in
private theorem conjugate_mulVec (M : Matrix n n ℂ) (x : n → ℂ) :
    (fun i => starRingEnd ℂ ((M *ᵥ x) i)) =
    M.map (fun z => star z) *ᵥ (fun i => starRingEnd ℂ (x i)) := by
  funext i
  simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, Complex.star_def]

/-- A quaternionic structure forces even complex dimension. -/
theorem even_antilinear {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (T : V →ₛₗ[starRingEnd ℂ] V) (hT : ∀ x, T (T x) = -x) : Even (Module.finrank ℂ V) := by
  classical
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    Matrix.of fun i j => b.equivFun (T (b j)) i
  have ht (x : V) : b.equivFun (T x) = M *ᵥ (fun j => starRingEnd ℂ (b.equivFun x j)) := by
    have hs : T x = ∑ j, starRingEnd ℂ (b.equivFun x j) • T (b j) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => T.map_smulₛₗ _ _
    rw [hs, map_sum]
    funext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, M,
      of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmat : M * M.map (fun z => star z) = -1 := by
    apply Matrix.mulVec_injective
    funext w
    obtain ⟨x, rfl⟩ := b.equivFun.surjective w
    have he := ht (T x)
    rw [hT, map_neg, ht x, conjugate_mulVec] at he
    simp only [conj_conj', mulVec_mulVec] at he
    rw [neg_mulVec, one_mulVec]
    exact he.symm
  simpa using kramers_card_even M (hmat.trans diag_neg.symm)

/-- Restriction to the generalized eigenspace of a real eigenvalue. -/
theorem even_real_root {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (B : Module.End ℂ V) (T : V →ₛₗ[starRingEnd ℂ] V)
    (hT : ∀ x, T (T x) = -x) (hB : ∀ x, T (B x) = B (T x))
    (z : ℂ) (hz : starRingEnd ℂ z = z) : Even (B.charpoly.rootMultiplicity z) := by
  let F := B - z • (1 : Module.End ℂ V)
  have hF (x : V) : T (F x) = F (T x) := by
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      T.map_smulₛₗ, hB, hz]
  have hp (m : ℕ) (x : V) : T ((F ^ m) x) = (F ^ m) (T x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, hF, ih, mul_apply_eq_comp]
  let E := B.maxGenEigenspace z
  have hE (x : V) (hx : x ∈ E) : T x ∈ E := by
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace B z x).mp hx
    refine (Module.End.mem_maxGenEigenspace B z (T x)).mpr ⟨m, ?_⟩
    exact (hp m x).symm.trans ((congrArg T hm).trans (map_zero T))
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  exact even_antilinear (T.restrict hE) (fun x => Subtype.ext (hT x))

/-- Kramers sign criterion including singular matrices: no nonzero-weight assumption. -/
theorem kramers_det (B U : Matrix n n ℂ) (hT : U * U.map (fun z => star z) = -1)
    (hB : U * B.map (fun z => star z) = B * U) : B.det.im = 0 ∧ 0 ≤ B.det.re := by
  have hdiag := hT.trans diag_neg.symm
  have hu := det_ne_zero_of_kramers U hdiag
  constructor
  · obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (det_eq_conj_det_of_commute U B hu hB).symm
    rw [hr, Complex.ofReal_im]
  apply det_re_nonneg_of_kramers B U hu hB hdiag
  intro z hz
  let T : (n → ℂ) →ₛₗ[starRingEnd ℂ] (n → ℂ) :=
    { toFun := fun x => U *ᵥ (fun i => starRingEnd ℂ (x i))
      map_add' := fun x y => by rw [← mulVec_add]; simp only [Pi.add_def, map_add]
      map_smul' := fun a x => by rw [← mulVec_smul]; simp only [Pi.smul_def, smul_eq_mul, map_mul] }
  rw [Polynomial.count_roots, ← Matrix.charpoly_mulVecLin]
  refine even_real_root B.mulVecLin T ?_ ?_ z hz
  · intro x
    change U *ᵥ (fun i => starRingEnd ℂ ((U *ᵥ fun j => starRingEnd ℂ (x j)) i)) = -x
    rw [conjugate_mulVec, mulVec_mulVec, hT, neg_mulVec, one_mulVec]
    simp only [conj_conj']
  · intro x
    change U *ᵥ (fun i => starRingEnd ℂ ((B *ᵥ x) i)) = B *ᵥ (U *ᵥ fun j => starRingEnd ℂ (x j))
    rw [conjugate_mulVec, mulVec_mulVec, hB, mulVec_mulVec]

end DQMC
