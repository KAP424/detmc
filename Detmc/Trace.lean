import Mathlib

/-!
# The free-fermion Fock trace and `det (1 + B)`

For a finite one-particle index type `n` and a matrix `B : Matrix n n ℂ`, the
occupation-number-basis diagonal matrix element of the free-fermion Fock-space
operator is the principal minor `det (B[s, s])` indexed by the occupied set
`s : Finset n`. Summing over all occupation configurations gives `fockTrace B`.

`fockTrace_eq_det` proves the purely finite-dimensional identity
`fockTrace B = det (1 + B)`.

The identity does not construct the second-quantization functor or the
occupation-number basis action on Fock space; connecting those objects to this
combinatorial sum remains an external step.
-/

open Matrix

noncomputable section

namespace DQMC

/-- The finite sum of all principal minors of `B`, indexed by the occupied
subsets `s : Finset n`, i.e. the diagonal part of the free-fermion Fock-space
trace in the occupation-number basis. -/
def fockTrace {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) : ℂ :=
  ∑ s : Finset n, (B.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

theorem fockTrace_eq_det {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    fockTrace B = (1 + B).det := by
  classical
  rw [add_comm (1 : Matrix n n ℂ) B]
  let D := (Matrix.detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ)
  change fockTrace B = D (fun i => B i + (1 : Matrix n n ℂ) i)
  have hfun : (fun i => B i + (1 : Matrix n n ℂ) i) =
      (fun i => B i) + (fun i => (1 : Matrix n n ℂ) i) := rfl
  rw [hfun, D.map_add_univ]
  unfold fockTrace
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [← Matrix.det_piecewise_one_eq_submatrix_det B s]
  rfl

end DQMC
