import Detmc.UVJGramBridge
import Detmc.UVJGramFacts
import Detmc.UVJGramTargetBridge
import Detmc.UVJRayCone

open Matrix
open scoped BigOperators
noncomputable section
namespace DQMC.UVJGram

/-! ## The literal class-0 channel and the sixteen facet pairings -/

def tgtF (b : Fin 6) : Fock.Op := toFock (tgtL b)

def testF (f : Fin 16) : Fock.Op := toFock (testMat f)

def diagPF (i : Fin 6) : Fock.Op := toFock (diagPL i)

def diagMF (j : Fin 10) : Fock.Op := toFock (diagML j)

def pairPF (i j : Fin 6) : Fock.Op := toFock (pairP0 i j)

def pairMF (i j : Fin 10) : Fock.Op := toFock (pairM0 i j)

/-- The literal class-0 interaction, written directly in the six target operators. -/
def interactionModel (U V : ℝ) (J : Fin 3 → ℝ) : Fock.Op :=
  U • tgtF 1 + V • tgtF 2 + J 0 • tgtF 3 + J 1 • tgtF 4 + J 2 • tgtF 5

/-- The same six target operators evaluated through the original Fock/CAR definitions. -/
def tgtFQ (b : Fin 6) : Fock.Op := toFock (tgtQ b)

def interactionModelQ (U V : ℝ) (J : Fin 3 → ℝ) : Fock.Op :=
  U • tgtFQ 1 + V • tgtFQ 2 + J 0 • tgtFQ 3 + J 1 • tgtFQ 4 + J 2 • tgtFQ 5

lemma tgtFQ_eq_tgtF (b : Fin 6) : tgtFQ b = tgtF b := by
  simp [tgtFQ, tgtF, tgtL_eq_tgtQ b]

lemma interactionModelQ_eq_interactionModel (U V : ℝ) (J : Fin 3 → ℝ) :
    interactionModelQ U V J = interactionModel U V J := by
  simp [interactionModelQ, interactionModel, tgtFQ_eq_tgtF]

/-- The symmetric Gram channel.  The literal `pairP0`/`pairM0` matrices live on the
strict upper triangle; the factor `2` turns the ordered double sum over `G` into
the symmetric-channel off-diagonal contribution. -/
def Hchan (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ) : Fock.Op :=
  (∑ i : Fin 6, Gp i i • diagPF i)
  + (2 : ℝ) • (∑ i : Fin 6, ∑ j : Fin 6, Gp i j • pairPF i j)
  + (∑ j : Fin 10, Gm j j • diagMF j)
  + (2 : ℝ) • (∑ i : Fin 10, ∑ j : Fin 10, Gm i j • pairMF i j)

/-- The six-component facet inequality in the `(U,V,J₀,J₁,J₂)` coordinates. -/
def facetIneq (U V : ℝ) (J : Fin 3 → ℝ) (f : Fin 16) : Prop :=
  0 ≤ (facetM f 1 : ℝ) * U + (facetM f 2 : ℝ) * V
      + (facetM f 3 : ℝ) * J 0 + (facetM f 4 : ℝ) * J 1
      + (facetM f 5 : ℝ) * J 2

lemma opInner_test_tgtF (f : Fin 16) (b : Fin 6) :
    opInner (testF f) (tgtF b) = (facetM f b : ℝ) := by
  rw [testF, tgtF, opInner_toFock, testMat_target]

lemma opInner_test_diagPF (f : Fin 16) (i : Fin 6) :
    opInner (testF f) (diagPF i) = (wPM f i : ℝ) := by
  rw [testF, diagPF, opInner_toFock, testMat_diagP]

lemma opInner_test_diagMF (f : Fin 16) (j : Fin 10) :
    opInner (testF f) (diagMF j) = (wMM f j : ℝ) := by
  rw [testF, diagMF, opInner_toFock, testMat_diagM]

lemma opInner_test_pairPF (f : Fin 16) (i j : Fin 6) :
    opInner (testF f) (pairPF i j) = 0 := by
  rw [testF, pairPF, opInner_toFock, testMat_pairP0]
  norm_num

lemma opInner_test_pairMF (f : Fin 16) (i j : Fin 10) :
    opInner (testF f) (pairMF i j) = 0 := by
  rw [testF, pairMF, opInner_toFock, testMat_pairM0]
  norm_num

lemma opInner_test_Hchan (f : Fin 16)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ) :
    opInner (testF f) (Hchan Gp Gm)
      = (∑ i : Fin 6, Gp i i * (wPM f i : ℝ))
        + (∑ j : Fin 10, Gm j j * (wMM f j : ℝ)) := by
  rw [Hchan]
  simp only [opInner_add_right, opInner_smul_right, opInner_sum_right]
  simp only [opInner_smul_right, opInner_test_diagPF, opInner_test_pairPF,
    opInner_test_diagMF, opInner_test_pairMF, mul_zero, Finset.sum_const_zero]
  ring

lemma opInner_test_interactionModel (f : Fin 16) (U V : ℝ) (J : Fin 3 → ℝ) :
    opInner (testF f) (interactionModel U V J)
      = (facetM f 1 : ℝ) * U + (facetM f 2 : ℝ) * V
        + (facetM f 3 : ℝ) * J 0 + (facetM f 4 : ℝ) * J 1
        + (facetM f 5 : ℝ) * J 2 := by
  simp [interactionModel, opInner_add_right, opInner_smul_right, opInner_test_tgtF]
  ring

/-- **Upper bound (class 0).**  Any symmetric Gram channel with PSD Gram matrices `Gp,Gm`
which equals the physical interaction operator has all sixteen facet inequalities. -/
theorem upper_of_gram (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModel U V J) :
    ∀ f : Fin 16, facetIneq U V J f := by
  intro f
  have hpair := opInner_test_Hchan f Gp Gm
  have hinter := opInner_test_interactionModel f U V J
  have heq : opInner (testF f) (Hchan Gp Gm) = opInner (testF f) (interactionModel U V J) := by
    rw [hH]
  rw [hinter] at heq
  rw [hpair] at heq
  have hdiag_nonneg : 0 ≤ (∑ i : Fin 6, Gp i i * (wPM f i : ℝ))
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

lemma abs_bound_of_two {U T : ℝ} (hp : 4 * U ≤ T) (hm : -4 * U ≤ T) :
    4 * |U| ≤ T := by
  have h1 : -T ≤ 4 * U := by linarith
  have h2 : |4 * U| ≤ T := abs_le.mpr ⟨h1, hp⟩
  have h3 : |4 * U| = 4 * |U| := by rw [abs_mul]; norm_num
  linarith

lemma add_swap_nonneg {a b : ℝ} (h : 0 ≤ a + b) : 0 ≤ b + a := by linarith

/-- The sixteen facets imply the five components of the projected ray criterion. -/
theorem rayCond_of_facetIneq (U V : ℝ) (J : Fin 3 → ℝ)
    (h : ∀ f : Fin 16, facetIneq U V J f) : DQMC.UVJRay.RayCond U V J := by
  have hs : (∑ i : Fin 3, J i) = J 0 + J 1 + J 2 := by
    simp [Fin.sum_univ_succ]
    ring
  have hp01 : 0 ≤ J 0 + J 1 := by
    have hh := h 3
    norm_num [facetIneq, facetM] at hh
    linarith
  have hp02 : 0 ≤ J 0 + J 2 := by
    have hh := h 4
    norm_num [facetIneq, facetM] at hh
    linarith
  have hp12 : 0 ≤ J 1 + J 2 := by
    have hh := h 5
    norm_num [facetIneq, facetM] at hh
    linarith
  have h6 : -4 * U ≤ (∑ i : Fin 3, J i) - 4 * V := by
    have hh := h 6
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h7 : 4 * U ≤ (∑ i : Fin 3, J i) - 4 * V := by
    have hh := h 7
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h8 : -4 * U ≤ (∑ i : Fin 3, J i) - 12 * V := by
    have hh := h 8
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h9 : 4 * U ≤ (∑ i : Fin 3, J i) - 12 * V := by
    have hh := h 9
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h10 : -4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 0 := by
    have hh := h 10
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h11 : 4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 0 := by
    have hh := h 11
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h12 : -4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 1 := by
    have hh := h 12
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h13 : 4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 1 := by
    have hh := h 13
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h14 : -4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 2 := by
    have hh := h 14
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  have h15 : 4 * U ≤ (∑ i : Fin 3, J i) - 4 * V + 2 * J 2 := by
    have hh := h 15
    norm_num [facetIneq, facetM] at hh
    rw [hs]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hh := h 0
      norm_num [facetIneq, facetM] at hh
      exact hh
    · have hh := h 1
      norm_num [facetIneq, facetM] at hh
      exact hh
    · have hh := h 2
      norm_num [facetIneq, facetM] at hh
      exact hh
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hp01
    · exact hp02
    · exact add_swap_nonneg hp01
    · exact absurd rfl hij
    · exact hp12
    · exact add_swap_nonneg hp02
    · exact add_swap_nonneg hp12
    · exact absurd rfl hij
  · exact abs_bound_of_two h7 h6
  · exact abs_bound_of_two h9 h8
  · intro i
    fin_cases i
    · exact abs_bound_of_two h11 h10
    · exact abs_bound_of_two h13 h12
    · exact abs_bound_of_two h15 h14

/-- **Class-0 upper bound, projected form.** -/
theorem class0_upper (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModel U V J) :
    DQMC.UVJRay.RayCond U V J :=
  rayCond_of_facetIneq U V J (upper_of_gram U V J Gp Gm hGp hGm hH)

/-- Class-0 upper bound with the interaction on the right-hand side expressed
through the original Fock/CAR targets `tgtQ`.  The channel `Hchan` is still the
literal-diagonal/literal-pair channel. -/
theorem class0_upper_Q (U V : ℝ) (J : Fin 3 → ℝ)
    (Gp : Matrix (Fin 6) (Fin 6) ℝ) (Gm : Matrix (Fin 10) (Fin 10) ℝ)
    (hGp : Gp.PosSemidef) (hGm : Gm.PosSemidef)
    (hH : Hchan Gp Gm = interactionModelQ U V J) :
    DQMC.UVJRay.RayCond U V J := by
  have hH' : Hchan Gp Gm = interactionModel U V J := by
    rw [hH, interactionModelQ_eq_interactionModel]
  exact class0_upper U V J Gp Gm hGp hGm hH'

end DQMC.UVJGram
