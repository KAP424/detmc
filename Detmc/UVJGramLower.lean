import Detmc.UVJGramUpper

/-!
# Class-0 PSD Gram lower bound with the one-body (number) shift

Third-stage completion for the class-0 PSD Gram channel:

* **Shifted upper bound (same caliber).**  `class0_upper_shift`: if `Gp, Gm`
  are positive semidefinite and `Hchan Gp Gm + lam • tgtFQ 0 =
  interactionModelQ U V J` holds for *some* real `lam`, then `RayCond U V J`.
  The shift is invisible to the sixteen test operators because column 0 of
  `facetM` vanishes (`opInner_test_tgtFQ_zero`).  Degenerate Gram matrices and
  boundary points are covered: the proof only uses nonnegativity of the
  diagonals of PSD matrices, exactly as in `UVJGramUpper.upper_of_gram`.

* **Constructive shifted lower bound.**  `class0_lower`: for arbitrary real
  parameters, `RayCond U V J` gives nonnegative-diagonal Gram matrices
  `witnessGp / witnessGm` (6×6 / 10×10, diagonal entries
  `(C, h/2, h/2, Bₖ/4)` resp. `(Aₖ/4, rₖ/2, rₖ/2, E)` in the conventions of
  `Tests/test_psd_cone.py:197-218`) together with the shift
  `lam = U/2 + 2*(C-E) + h - ∑ r` such that
  `Hchan Gp Gm + lam • tgtFQ 0 = interactionModelQ U V J`.
  The ray `(h, r)` comes from `DQMC.UVJRay.ray_region_iff`; the coefficients
  `(C, E, A, B)` are the deterministic projection witness of `DQMC.UVJ`
  (`proj_density`, `proj_spinU`, `proj_sum_nonneg`, `proj_diff_nonneg`,
  `proj_budget`) at the ray-transformed point, plus `Cone.Region.exists_fits`.
  The operator identity `witness_diag_identity` is assembled from twelve
  diagonal package identities `eId1 .. eId6c` relating the sixteen literal
  squares `diagPL i`, `diagML j` to the six literal targets `tgtL b`; each is
  a finite rational check (`native_decide`) on the literal tables, so no CAR
  product expansion is required.

* **The unshifted proposition is false.**  `no_shift_budget`: any *unshifted*
  witness satisfies the extra necessary condition `U + 2*V ≤ 0` — evaluate the
  channel on the completely occupied state: every traceless bilinear kills it
  and only `Q₀ = N` survives, so the `(15,15)` matrix element forces
  `-16 * Gp 0 0 = 2*U + 4*V` with `Gp 0 0 ≥ 0`.  `class0_noshift_separation`
  exhibits the RayCond point `(U, V, J) = (1, 0, (4,4,4))` with
  `U + 2*V = 1 > 0`: a strict counterexample with a one-entry computation.
  Hence the shift `λ` in `Tests/test_psd_cone.py:158-218` is necessary, not a
  convenience; the physical proposition is exactly the shifted one proved
  here, and `class0_shifted_iff` upgrades it to a full classification.

Trust dependencies (axiom audit): the twelve package identities, the
`fullProj` evaluation facts are `native_decide` finite checks; all other
arguments are `native_decide`-free.  See the `#print axioms` block at the end
and the accompanying report for the full list.
-/

open Matrix
open scoped BigOperators
noncomputable section
namespace DQMC.UVJGram

/-! ## Generic helpers -/

/-- Sum over `Fin 6`, expanded. -/
theorem sum_univ_six {M : Type*} [AddCommGroup M] (f : Fin 6 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hu : (Finset.univ : Finset (Fin 6)) =
      insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))) := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_empty]
  abel

/-- Sum over `Fin 10`, expanded. -/
theorem sum_univ_ten {M : Type*} [AddCommGroup M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have hu : (Finset.univ : Finset (Fin 10)) =
      insert 9 (insert 8 (insert 7 (insert 6 (insert 5 (insert 4 (insert 3
        (insert 2 (insert 1 (insert 0 ∅)))))))))) := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_empty]
  abel

/-- `toFock` of the zero matrix is the zero operator. -/
lemma toFock_zero : toFock (0 : CMat 16) = 0 := by
  simp [toFock, ofQFin]

/-- The pair tables vanish on the diagonal: they are strict upper triangle
tables with a `(0, 0)` default. -/
lemma pairP0_self (i : Fin 6) : pairP0 i i = 0 := by
  fin_cases i <;> rfl

lemma pairM0_self (j : Fin 10) : pairM0 j j = 0 := by
  fin_cases j <;> rfl

/-! ## The twelve diagonal package identities

Finite rational checks on the literal tables; the Fock-level entry forms are
exactly the shapes consumed by the witness certificate. -/

lemma eId1 (s t : Fock.State) :
    (diagPF 0) s t + (tgtF 0) s t + 2 * (tgtF 1) s t + 2 * (tgtF 2) s t = 0 := by
  have h : cmatAdd (diagPL 0) (cmatAdd (tgtL 0)
      (cmatAdd (cmatScale 2 (tgtL 1)) (cmatScale 2 (tgtL 2)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagPF, tgtF, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId2 (s t : Fock.State) :
    (diagMF 9) s t - (tgtF 0) s t - 2 * (tgtF 1) s t + 2 * (tgtF 2) s t = 0 := by
  have h : cmatSub (diagML 9) (cmatAdd (tgtL 0)
      (cmatSub (cmatScale 2 (tgtL 1)) (cmatScale 2 (tgtL 2)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId3a (s t : Fock.State) :
    (diagMF 0) s t - (tgtF 0) s t + 2 * (tgtF 1) s t - 8 * (tgtF 3) s t = 0 := by
  have h : cmatSub (diagML 0) (cmatAdd (tgtL 0)
      (cmatSub (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 3)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId3b (s t : Fock.State) :
    (diagMF 1) s t - (tgtF 0) s t + 2 * (tgtF 1) s t - 8 * (tgtF 4) s t = 0 := by
  have h : cmatSub (diagML 1) (cmatAdd (tgtL 0)
      (cmatSub (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 4)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId3c (s t : Fock.State) :
    (diagMF 2) s t - (tgtF 0) s t + 2 * (tgtF 1) s t - 8 * (tgtF 5) s t = 0 := by
  have h : cmatSub (diagML 2) (cmatAdd (tgtL 0)
      (cmatSub (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 5)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId4a (s t : Fock.State) :
    (diagPF 3) s t + (tgtF 0) s t - 2 * (tgtF 1) s t - 8 * (tgtF 3) s t = 0 := by
  have h : cmatAdd (diagPL 3) (cmatSub (tgtL 0)
      (cmatAdd (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 3)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagPF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId4b (s t : Fock.State) :
    (diagPF 4) s t + (tgtF 0) s t - 2 * (tgtF 1) s t - 8 * (tgtF 4) s t = 0 := by
  have h : cmatAdd (diagPL 4) (cmatSub (tgtL 0)
      (cmatAdd (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 4)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagPF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId4c (s t : Fock.State) :
    (diagPF 5) s t + (tgtF 0) s t - 2 * (tgtF 1) s t - 8 * (tgtF 5) s t = 0 := by
  have h : cmatAdd (diagPL 5) (cmatSub (tgtL 0)
      (cmatAdd (cmatScale 2 (tgtL 1)) (cmatScale 8 (tgtL 5)))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_sub, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagPF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId5 (s t : Fock.State) :
    (diagPF 1) s t + (diagPF 2) s t + 2 * (tgtF 0) s t - 2 * (tgtF 2) s t
      - 8 * ((tgtF 3) s t + (tgtF 4) s t + (tgtF 5) s t) = 0 := by
  have h : cmatAdd (cmatAdd (diagPL 1) (diagPL 2)) (cmatAdd (cmatScale 2 (tgtL 0))
      (cmatNeg (cmatAdd (cmatScale 2 (tgtL 2)) (cmatScale 8
        (cmatAdd (tgtL 3) (cmatAdd (tgtL 4) (tgtL 5))))))) = 0 := by native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_neg, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagPF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId6a (s t : Fock.State) :
    (diagMF 3) s t + (diagMF 6) s t - 2 * (tgtF 0) s t + 2 * (tgtF 2) s t
      - 8 * ((tgtF 3) s t + (tgtF 4) s t + (tgtF 5) s t) + 16 * (tgtF 3) s t = 0 := by
  have h : cmatAdd (cmatAdd (diagML 3) (diagML 6)) (cmatAdd (cmatNeg (cmatScale 2 (tgtL 0)))
      (cmatAdd (cmatScale 2 (tgtL 2)) (cmatAdd (cmatNeg (cmatScale 8
        (cmatAdd (tgtL 3) (cmatAdd (tgtL 4) (tgtL 5))))) (cmatScale 16 (tgtL 3))))) = 0 := by
    native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_neg, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId6b (s t : Fock.State) :
    (diagMF 4) s t + (diagMF 7) s t - 2 * (tgtF 0) s t + 2 * (tgtF 2) s t
      - 8 * ((tgtF 3) s t + (tgtF 4) s t + (tgtF 5) s t) + 16 * (tgtF 4) s t = 0 := by
  have h : cmatAdd (cmatAdd (diagML 4) (diagML 7)) (cmatAdd (cmatNeg (cmatScale 2 (tgtL 0)))
      (cmatAdd (cmatScale 2 (tgtL 2)) (cmatAdd (cmatNeg (cmatScale 8
        (cmatAdd (tgtL 3) (cmatAdd (tgtL 4) (tgtL 5))))) (cmatScale 16 (tgtL 4))))) = 0 := by
    native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_neg, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

lemma eId6c (s t : Fock.State) :
    (diagMF 5) s t + (diagMF 8) s t - 2 * (tgtF 0) s t + 2 * (tgtF 2) s t
      - 8 * ((tgtF 3) s t + (tgtF 4) s t + (tgtF 5) s t) + 16 * (tgtF 5) s t = 0 := by
  have h : cmatAdd (cmatAdd (diagML 5) (diagML 8)) (cmatAdd (cmatNeg (cmatScale 2 (tgtL 0)))
      (cmatAdd (cmatScale 2 (tgtL 2)) (cmatAdd (cmatNeg (cmatScale 8
        (cmatAdd (tgtL 3) (cmatAdd (tgtL 4) (tgtL 5))))) (cmatScale 16 (tgtL 5))))) = 0 := by
    native_decide
  have e := congrArg toFock h
  simp only [toFock_add, toFock_neg, toFock_scale, toFock_zero] at e
  have e2 := congrFun e s t
  simp only [diagMF, tgtF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at e2 ⊢
  linear_combination e2

/-! ## Diagonal-Gram reduction of the channel -/

/-- A diagonal Gram uses only the diagonal tables: the pair contribution
vanishes because `pairP0`/`pairM0` are zero on the diagonal. -/
lemma diag_hchan_eq (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hp : ∀ i j, i ≠ j → Gp i j = 0) (hm : ∀ i j, i ≠ j → Gm i j = 0) :
    Hchan Gp Gm = (∑ i, Gp i i • diagPF i) + (∑ j, Gm j j • diagMF j) := by
  rw [Hchan]
  have hp1 : (∑ i : Fin 6, ∑ j : Fin 6, Gp i j • pairPF i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h2 : (∑ j : Fin 6, Gp i j • pairPF i j) = Gp i i • pairPF i i := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        rw [hp i j hj, zero_smul]
      · intro hc
        exact absurd rfl hc
    rw [h2, pairPF, pairP0_self, toFock_zero, smul_zero]
  have hm1 : (∑ i : Fin 10, ∑ j : Fin 10, Gm i j • pairMF i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h2 : (∑ j : Fin 10, Gm i j • pairMF i j) = Gm i i • pairMF i i := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        rw [hm i j hj, zero_smul]
      · intro hc
        exact absurd rfl hc
    rw [h2, pairMF, pairM0_self, toFock_zero, smul_zero]
  rw [hp1, hm1, smul_zero, zero_add, add_zero]

/-! ## The diagonal witness -/

/-- Diagonal of the plus-sector witness Gram: `(C, h/2, h/2, B₀/4, B₁/4, B₂/4)`
on `(I0, X0, Y0, ZX, ZY, ZZ)`, matching `Tests/test_psd_cone.py:197-218`. -/
def witnessGpD (C h : ℝ) (B : Fin 3 → ℝ) : Fin 6 → ℝ := fun i =>
  if i = 0 then C else if i = 1 then h / 2 else if i = 2 then h / 2 else
    if i = 3 then B 0 / 4 else if i = 4 then B 1 / 4 else B 2 / 4

/-- Diagonal of the minus-sector witness Gram:
`(A₀/4, A₁/4, A₂/4, r₀/2, r₁/2, r₂/2, r₀/2, r₁/2, r₂/2, E)` on
`(IX, IY, IZ, XX, XY, XZ, YX, YY, YZ, Z0)`. -/
def witnessGmD (A r : Fin 3 → ℝ) (E : ℝ) : Fin 10 → ℝ := fun j =>
  if j = 0 then A 0 / 4 else if j = 1 then A 1 / 4 else if j = 2 then A 2 / 4 else
    if j = 3 then r 0 / 2 else if j = 4 then r 1 / 2 else if j = 5 then r 2 / 2 else
      if j = 6 then r 0 / 2 else if j = 7 then r 1 / 2 else if j = 8 then r 2 / 2 else E

def witnessGp (C h : ℝ) (B : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (witnessGpD C h B)

def witnessGm (A r : Fin 3 → ℝ) (E : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.diagonal (witnessGmD A r E)

lemma witnessGp_psd {C h : ℝ} {B : Fin 3 → ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hB : ∀ k, 0 ≤ B k) : (witnessGp C h B).PosSemidef := by
  rw [witnessGp, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp only [witnessGpD] <;>
    linarith [hC, hh, hB 0, hB 1, hB 2]

lemma witnessGm_psd {A r : Fin 3 → ℝ} {E : ℝ} (hA : ∀ k, 0 ≤ A k) (hr : ∀ k, 0 ≤ r k)
    (hE : 0 ≤ E) : (witnessGm A r E).PosSemidef := by
  rw [witnessGm, Matrix.posSemidef_diagonal_iff]
  intro j
  fin_cases j <;> simp only [witnessGmD] <;>
    linarith [hA 0, hA 1, hA 2, hr 0, hr 1, hr 2, hE]

lemma witnessGp_offdiag (C h : ℝ) (B : Fin 3 → ℝ) (i j : Fin 6) (hij : i ≠ j) :
    witnessGp C h B i j = 0 := by
  simp [witnessGp, Matrix.diagonal_apply, hij]

lemma witnessGm_offdiag (A r : Fin 3 → ℝ) (E : ℝ) (i j : Fin 10) (hij : i ≠ j) :
    witnessGm A r E i j = 0 := by
  simp [witnessGm, Matrix.diagonal_apply, hij]

/-- **Main shifted witness identity (diagonal Gram).**
Given the three coefficient equations of the eight-square witness — density
`-2(C+E) = V - h + ∑ r`, exchange `4h + 2(Aₖ+Bₖ) + 4∑r - 8rₖ = Jₖ`, and onsite
`∑(Bₖ-Aₖ)/2 = U + 2(C-E)` — the diagonal Gram channel plus the number shift
`λ = U/2 + 2(C-E) + h - ∑ r` reproduces the interaction exactly.  The proof is
entrywise: after the diagonal reduction, every entry is a linear form in the
seventeen real parameters with rational literal coefficients, and the
certificate combines the twelve package identities with the three coefficient
equations. -/
theorem witness_diag_identity (U V : ℝ) (J h : ℝ) (rA B : Fin 3 → ℝ) (C E : ℝ)
    (hdens : -2 * (C + E) = V - h + (rA 0 + rA 1 + rA 2))
    (hexch : ∀ k, 4 * h + 2 * (A k + B k) + 4 * (rA 0 + rA 1 + rA 2) - 8 * rA k = J k)
    (honsite : ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2)) / 2 = U + 2 * (C - E)) :
    Hchan (witnessGp C h B) (witnessGm A rA E)
      + (U / 2 + 2 * (C - E) + h - (rA 0 + rA 1 + rA 2)) • tgtFQ 0
      = interactionModelQ U V J := by
  rw [diag_hchan_eq (witnessGp C h B) (witnessGm A rA E)
    (witnessGp_offdiag C h B) (witnessGm_offdiag A rA E)]
  simp only [interactionModelQ, tgtFQ_eq_tgtF]
  simp only [sum_univ_six, sum_univ_ten]
  simp only [witnessGp, Matrix.diagonal_apply, witnessGpD, witnessGm, witnessGmD]
  ext s t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.neg_apply, Complex.real_smul]
  linear_combination (norm := ring_nf)
    (C * (eId1 s t)
    + (h / 2) * (eId5 s t)
    + (B 0 / 4) * (eId4a s t) + (B 1 / 4) * (eId4b s t) + (B 2 / 4) * (eId4c s t)
    + (A 0 / 4) * (eId3a s t) + (A 1 / 4) * (eId3b s t) + (A 2 / 4) * (eId3c s t)
    + (rA 0 / 2) * (eId6a s t) + (rA 1 / 2) * (eId6b s t) + (rA 2 / 2) * (eId6c s t)
    + E * (eId2 s t)
    + honsite * ((tgtF 1) s t) - (honsite / 2) * ((tgtF 0) s t)
    + hdens * ((tgtF 2) s t)
    + hexch 0 * ((tgtF 3) s t) + hexch 1 * ((tgtF 4) s t) + hexch 2 * ((tgtF 5) s t))

/-! ## The constructive lower bound -/

/-- **Class-0 shifted lower bound.**  For arbitrary real parameters, `RayCond`
implies the existence of nonnegative-diagonal PSD Gram matrices and a real
shift `λ` with `Hchan + λ • tgtFQ 0 = interactionModelQ`.  The ray `(h, r)` is
taken from `ray_region_iff` (covering the `V > 0`, all-axes-nonnegative and
single-negative-axis cases, including degenerate and boundary rays). -/
theorem class0_lower (U V : ℝ) (J : DQMC.UVJRay.Axes)
    (hc : DQMC.UVJRay.RayCond U V J) :
    ∃ Gp Gm lam, Gp.PosSemidef ∧ Gm.PosSemidef ∧
      Hchan Gp Gm + lam • tgtFQ 0 = interactionModelQ U V J := by
  obtain ⟨w, rv, hw, hrv, hreg⟩ := (DQMC.UVJRay.ray_region_iff U V J).mpr hc
  have hs : 0 ≤ (∑ k, (fun _ => (1 : ℝ)) k * DQMC.UVJRay.rayJ J w rv k) :=
    Finset.sum_nonneg fun k _ => hreg.1 k
  have hub := DQMC.UVJ.proj_budget U (DQMC.UVJRay.rayV V w rv) hreg.2.1
    (∑ k, (fun _ => (1 : ℝ)) k * DQMC.UVJRay.rayJ J w rv k) hs hreg.2.2
  obtain ⟨A, B, hAB⟩ := (Cone.Region (fun _ => (1 : ℝ))
    (U - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv)))
    (DQMC.UVJRay.rayJ J w rv)).exists_fits (fun _ => Or.inl rfl)
  have hA : ∀ k, 0 ≤ A k := fun k => by simpa using hAB.plus k
  have hB : ∀ k, 0 ≤ B k := fun k => by simpa using hAB.minus k
  have hC : 0 ≤ (-DQMC.UVJRay.rayV V w rv
      - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4 :=
    DQMC.UVJ.proj_sum_nonneg U (DQMC.UVJRay.rayV V w rv) hreg.2.1
  have hE : 0 ≤ (-DQMC.UVJRay.rayV V w rv
      + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4 :=
    DQMC.UVJ.proj_diff_nonneg U (DQMC.UVJRay.rayV V w rv)
  have hdensE : -2 * ((-DQMC.UVJRay.rayV V w rv
        - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
      + (-DQMC.UVJRay.rayV V w rv
        + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4)
      = V - w + (rv 0 + rv 1 + rv 2) := by
    rw [DQMC.UVJRay.rayV, DQMC.UVJRay.sum_univ_three]
    ring
  have hspinE : U + 2 * ((-DQMC.UVJRay.rayV V w rv
        - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
      - (-DQMC.UVJRay.rayV V w rv
        + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4)
      = U - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv)) :=
    DQMC.UVJ.proj_spinU U (DQMC.UVJRay.rayV V w rv)
  have hsumBA : ∑ k, (B k - A k) = (B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2) :=
    DQMC.UVJRay.sum_univ_three _
  have honsiteE : ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2)) / 2
      = U + 2 * ((-DQMC.UVJRay.rayV V w rv
          - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
        - (-DQMC.UVJRay.rayV V w rv
          + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4) := by
    rw [hsumBA, hAB.onsite, hspinE]
    ring
  have hexchE : ∀ k, 4 * w + 2 * (A k + B k) + 4 * (rv 0 + rv 1 + rv 2) - 8 * rv k
      = J k := by
    intro k
    rw [hAB.exchange k]
    simp only [DQMC.UVJRay.rayJ, DQMC.UVJRay.sum_univ_three]
    ring
  exact ⟨witnessGp (-DQMC.UVJRay.rayV V w rv
      - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4 w B,
    witnessGm A rv (-DQMC.UVJRay.rayV V w rv
      + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4,
    U / 2 + 2 * ((-DQMC.UVJRay.rayV V w rv
        - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
      - (-DQMC.UVJRay.rayV V w rv
        + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4)
      + w - (rv 0 + rv 1 + rv 2),
    witnessGp_psd hC hw hB, witnessGm_psd hA hrv hE,
    witness_diag_identity U V J w rv B
      (-DQMC.UVJRay.rayV V w rv
        - max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
      (-DQMC.UVJRay.rayV V w rv
        + max (DQMC.UVJRay.rayV V w rv) (min U (-DQMC.UVJRay.rayV V w rv))) / 4
      hdensE hexchE honsiteE⟩

/-! ## The shifted upper bound (facetM column 0 vanishes) -/

/-- The test operators do not see the number operator: column 0 of `facetM`
is identically zero, so any multiple of `tgtFQ 0` added to the channel is
invisible to all sixteen facet inequalities. -/
lemma opInner_test_tgtFQ_zero (f : Fin 16) : opInner (testF f) (tgtFQ 0) = 0 := by
  rw [tgtFQ_eq_tgtF, opInner_test_tgtF]
  fin_cases f <;> norm_num [facetM]

/-- **Class-0 shifted upper bound (same caliber).**  Any PSD Gram channel that
reproduces the interaction *up to a multiple of the number operator* still
satisfies all sixteen facet inequalities, hence `RayCond`.  Degenerate Gram
matrices and boundary points need no special treatment: the argument only uses
nonnegativity of the diagonals of PSD matrices. -/
theorem class0_upper_shift (U V : ℝ) (J : DQMC.UVJRay.Axes)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ) (lam : ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm + lam • tgtFQ 0 = interactionModelQ U V J) :
    DQMC.UVJRay.RayCond U V J := by
  have hkey : ∀ f : Fin 16, facetIneq U V J f := by
    intro f
    have hpair := opInner_test_Hchan f Gp Gm
    have hinter := opInner_test_interactionModel f U V J
    have h3 : opInner (testF f) (Hchan Gp Gm) + lam * opInner (testF f) (tgtFQ 0)
        = opInner (testF f) (interactionModel U V J) := by
      have h4 := congrArg (opInner (testF f)) hH
      rw [opInner_add_right, opInner_smul_right,
        interactionModelQ_eq_interactionModel] at h4
      exact h4
    rw [opInner_test_tgtFQ_zero, mul_zero, add_zero] at h3
    rw [hinter] at h3
    rw [hpair] at h3
    have hdiag : 0 ≤ (∑ i : Fin 6, Gp i i * (wPM f i : ℝ))
        + (∑ j : Fin 10, Gm j j * (wMM f j : ℝ)) := by
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro i _
        exact mul_nonneg hGp.diag_nonneg (by exact_mod_cast wPM_nonneg f i)
      · apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg hGm.diag_nonneg (by exact_mod_cast wMM_nonneg f j)
    rw [facetIneq]
    linarith
  exact DQMC.UVJRay.rayCond_of_facetIneq U V J hkey

/-- **Class-0 classification (shifted cone).**  `RayCond` holds exactly when
the interaction lies in the PSD Gram cone spanned by the class-0 channel plus
an arbitrary multiple of the number operator. -/
theorem class0_shifted_iff (U V : ℝ) (J : DQMC.UVJRay.Axes) :
    DQMC.UVJRay.RayCond U V J ↔
      ∃ Gp Gm lam, Gp.PosSemidef ∧ Gm.PosSemidef ∧
        Hchan Gp Gm + lam • tgtFQ 0 = interactionModelQ U V J :=
  ⟨class0_lower U V J, fun h =>
    match h with
    | ⟨Gp, Gm, lam, h1, h2, h3⟩ => class0_upper_shift U V J Gp Gm lam h1 h2 h3⟩

/-! ## The unshifted proposition is false: strict separation -/

/-- The rank-one projector onto the completely occupied state. -/
def fullProjR : Matrix (Fin 16) (Fin 16) ℚ :=
  Matrix.of fun i j => if i = 15 ∧ j = 15 then (1 : ℚ) else 0

def fullProj : CMat 16 := (fullProjR, 0)

lemma innerQ_full_diagP_zero : innerQ fullProj (diagPL 0) = -16 := by
  native_decide

lemma innerQ_full_diagP_off (i : Fin 6) (hi : i ≠ 0) :
    innerQ fullProj (diagPL i) = 0 := by
  fin_cases i <;> native_decide

lemma innerQ_full_diagM (j : Fin 10) : innerQ fullProj (diagML j) = 0 := by
  fin_cases j <;> native_decide

lemma innerQ_full_pairP (i j : Fin 6) : innerQ fullProj (pairP0 i j) = 0 := by
  fin_cases i <;> fin_cases j <;> native_decide

lemma innerQ_full_pairM (i j : Fin 10) : innerQ fullProj (pairM0 i j) = 0 := by
  fin_cases i <;> fin_cases j <;> native_decide

lemma innerQ_full_tgt0 : innerQ fullProj (tgtL 0) = 4 := by
  native_decide

lemma innerQ_full_tgt1 : innerQ fullProj (tgtL 1) = 2 := by
  native_decide

lemma innerQ_full_tgt2 : innerQ fullProj (tgtL 2) = 4 := by
  native_decide

lemma innerQ_full_tgtSS (b : Fin 6) (hb : 3 ≤ b.val) :
    innerQ fullProj (tgtL b) = 0 := by
  fin_cases b <;> native_decide

/-- On the fully occupied state every traceless bilinear vanishes and only
`Q₀ = N` survives, so the unshifted channel evaluates to `-16 * Gp 0 0`. -/
lemma opInner_full_Hchan (Gp : Matrix (Fin 6) (Fin 6) ℝ)
    (Gm : Matrix (Fin 10) (Fin 10) ℝ) :
    opInner (toFock fullProj) (Hchan Gp Gm) = -16 * Gp 0 0 := by
  rw [Hchan]
  simp only [diagPF, diagMF, pairPF, pairMF, opInner_add_right, opInner_smul_right,
    opInner_sum_right, opInner_toFock]
  have h1 : (∑ i : Fin 6, Gp i i * innerQ fullProj (diagPL i)) = -16 * Gp 0 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [innerQ_full_diagP_zero, mul_comm]
    · intro i _ hi
      rw [innerQ_full_diagP_off i hi, mul_zero]
    · intro hc
      exact absurd rfl hc
  have h2 : (∑ i : Fin 6, ∑ j : Fin 6, Gp i j * innerQ fullProj (pairP0 i j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [innerQ_full_pairP i j, mul_zero]
  have h3 : (∑ j : Fin 10, Gm j j * innerQ fullProj (diagML j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [innerQ_full_diagM j, mul_zero]
  have h4 : (∑ i : Fin 10, ∑ j : Fin 10, Gm i j * innerQ fullProj (pairM0 i j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [innerQ_full_pairM i j, mul_zero]
  simp only [h1, h2, h3, h4]
  ring

/-- **Necessary condition for an unshifted witness:** `U + 2*V ≤ 0`. -/
theorem no_shift_budget (U V : ℝ) (J : DQMC.UVJRay.Axes)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModelQ U V J) : U + 2 * V ≤ 0 := by
  have h1 := opInner_full_Hchan Gp Gm
  have h2 : opInner (toFock fullProj) (interactionModelQ U V J) = 2 * U + 4 * V := by
    rw [interactionModelQ_eq_interactionModel]
    simp only [interactionModel, tgtF, opInner_add_right, opInner_smul_right,
      opInner_toFock]
    rw [innerQ_full_tgt0, innerQ_full_tgt1, innerQ_full_tgt2,
      innerQ_full_tgtSS 3 (by decide), innerQ_full_tgtSS 4 (by decide),
      innerQ_full_tgtSS 5 (by decide), mul_zero, zero_mul]
    ring
  rw [hH] at h1
  rw [h2] at h1
  have h3 : 0 ≤ Gp 0 0 := hGp.diag_nonneg
  linarith

/-- **Strict counterexample to the unshifted proposition.**  The point
`(U, V, J) = (1, 0, (4,4,4))` satisfies `RayCond` (it is deep inside the ray
region) but admits no PSD Gram witness of the *unshifted* identity, because
`U + 2*V = 1 > 0` violates `no_shift_budget`.  Hence the one-body shift
`λ` in `Tests/test_psd_cone.py:158-218` is necessary, not a convenience. -/
theorem class0_noshift_separation :
    DQMC.UVJRay.RayCond 1 0 (fun _ => (4 : ℝ)) ∧
      ¬ ∃ Gp Gm, Gp.PosSemidef ∧ Gm.PosSemidef ∧
        Hchan Gp Gm = interactionModelQ 1 0 (fun _ => (4 : ℝ)) := by
  refine ⟨⟨fun i => ?_, ?_, ?_, ?_, fun i => ?_⟩, ?_⟩
  · intro i
    norm_num
  · intro i j hij
    norm_num
  · norm_num [DQMC.UVJRay.sum_univ_three]
  · norm_num [DQMC.UVJRay.sum_univ_three]
  · norm_num [DQMC.UVJRay.sum_univ_three]
  · rintro ⟨Gp, Gm, h1, h2, h3⟩
    have h4 := no_shift_budget 1 0 (fun _ => (4 : ℝ)) Gp Gm h1 h2 h3
    norm_num at h4

/-! ## Axiom audit -/

#print axioms DQMC.UVJGram.class0_lower
#print axioms DQMC.UVJGram.class0_upper_shift
#print axioms DQMC.UVJGram.class0_shifted_iff
#print axioms DQMC.UVJGram.witness_diag_identity
#print axioms DQMC.UVJGram.no_shift_budget
#print axioms DQMC.UVJGram.class0_noshift_separation

end DQMC.UVJGram
