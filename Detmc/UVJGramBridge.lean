import Detmc.UVJGramDefs

open Matrix
open scoped BigOperators
noncomputable section
namespace DQMC.UVJGram

def ketStateEquiv : Fin 16 ≃ Fock.State :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 4) (Fin 4))

def ofQFin (A : CMat 16) : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j =>
    ((A.1 i j : Rat) : ℂ) + ((A.2 i j : Rat) : ℂ) * Complex.I

def toFock (A : CMat 16) : Fock.Op :=
  (Matrix.reindexRingEquiv ℂ ketStateEquiv) (ofQFin A)

lemma toFock_apply (A : CMat 16) (s t : Fock.State) :
    toFock A s t = ofQFin A (ketStateEquiv.symm s) (ketStateEquiv.symm t) := by
  rw [toFock]
  rfl

noncomputable def opInner (A B : Fock.Op) : ℝ :=
  ∑ i : Fin 16, ∑ j : Fin 16,
    ((A (ketStateEquiv i) (ketStateEquiv j)).re *
        (B (ketStateEquiv i) (ketStateEquiv j)).re +
      (A (ketStateEquiv i) (ketStateEquiv j)).im *
        (B (ketStateEquiv i) (ketStateEquiv j)).im)

theorem opInner_toFock (A B : CMat 16) :
    opInner (toFock A) (toFock B) = (innerQ A B : ℝ) := by
  simp only [opInner, innerQ, toFock_apply]
  simp only [Equiv.symm_apply_apply, ofQFin, Matrix.of_apply]
  push_cast
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf
  simp

lemma opInner_add_left (A A' B : Fock.Op) :
    opInner (A + A') B = opInner A B + opInner A' B := by
  simp [opInner, Matrix.add_apply, Complex.add_re, Complex.add_im,
    add_mul, Finset.sum_add_distrib]
  ring_nf

lemma opInner_smul_left (r : ℝ) (A B : Fock.Op) :
    opInner (r • A) B = r * opInner A B := by
  simp [opInner, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

lemma opInner_comm (A B : Fock.Op) : opInner A B = opInner B A := by
  simp [opInner, mul_comm]

lemma opInner_sum_left {ι : Type*} [Fintype ι] (A : ι → Fock.Op) (B : Fock.Op) :
    opInner (∑ i, A i) B = ∑ i, opInner (A i) B := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simp [opInner]
  · intro a s ha ih
    simp [Finset.sum_insert ha, opInner_add_left, ih]

lemma opInner_add_right (A B B' : Fock.Op) :
    opInner A (B + B') = opInner A B + opInner A B' := by
  rw [opInner_comm A (B + B'), opInner_add_left,
    opInner_comm B A, opInner_comm B' A]

lemma opInner_smul_right (r : ℝ) (A B : Fock.Op) :
    opInner A (r • B) = r * opInner A B := by
  rw [opInner_comm A (r • B), opInner_smul_left, opInner_comm B A]

lemma opInner_sum_right {ι : Type*} [Fintype ι] (A : Fock.Op) (B : ι → Fock.Op) :
    opInner A (∑ i, B i) = ∑ i, opInner A (B i) := by
  rw [opInner_comm A (∑ i, B i), opInner_sum_left]
  congr 1
  funext i
  exact opInner_comm (B i) A

end DQMC.UVJGram
