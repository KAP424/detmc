import Detmc.UVJGramFacts

/-!
# Proven-correct sparse cache for the 16x16 CAR operators

The dense rational matrices `bil i j`, `Q k` are extremely sparse (at most 16
nonzero entries).  Evaluating dense products or Frobenius pairings term by term
in the kernel is the compile-time bottleneck of the previous approach.  This
module provides a *proven-correct* sparse layer:

* `smatOf s` materialises a sparse list `s` as a dense pair of rational matrices;
* `smatOf_prod` proves that the sparse product `sprod s t` materialises to the
  dense matrix product `cmatMul (smatOf s) (smatOf t)`;
* `sparsePair_eq` computes Frobenius pairings of sparse matrices as small
  rational sums;
* `bilCache` stores the 16 bilinears `bil i j` and `bil_eq_smatOf` proves the
  cache agrees with the original definition entrywise (kernel `decide`).

No `native_decide` and no `sorry` is used anywhere in this file.
-/

open Matrix
open scoped BigOperators

namespace DQMC.UVJGram

/-! ## Sparse representation -/

/-- One sparse entry of a 16x16 complex-rational matrix: `(row, col, re, im)`. -/
abbrev SparseEntry := (Fin 16 × Fin 16) × (ℚ × ℚ)

/-- A sparse 16x16 complex-rational matrix; the list keeps multiplicities. -/
abbrev Sparse16 := List SparseEntry

/-- Entry constructor from natural coordinates. -/
def E (r c : ℕ) (re im : ℚ) : SparseEntry :=
  ((⟨r % 16, by omega⟩, ⟨c % 16, by omega⟩), (re, im))

/-- Materialise a sparse matrix: entry `(i, j)` is the sum of all matching entries. -/
def smatOf (s : Sparse16) : CMat 16 :=
  ((fun i j => (s.map fun e => if e.1.1 = i ∧ e.1.2 = j then e.2.1 else 0).sum :
      RMat 16),
   (fun i j => (s.map fun e => if e.1.1 = i ∧ e.1.2 = j then e.2.2 else 0).sum :
      RMat 16))

/-- Equality of pairs of matrices is entrywise equality. -/
theorem cmat_eq {A B : CMat 16}
    (h1 : ∀ i j, A.1 i j = B.1 i j) (h2 : ∀ i j, A.2 i j = B.2 i j) : A = B := by
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  have e1 : a1 = b1 := by ext i j; exact h1 i j
  have e2 : a2 = b2 := by ext i j; exact h2 i j
  rw [e1, e2]

theorem cmatAdd_eq_add (A B : CMat 16) : cmatAdd A B = A + B := rfl

/-- `cmatMul` distributes over `cmatAdd` on the left. -/
theorem cmatMul_add (A B C : CMat 16) :
    cmatMul (cmatAdd A B) C = cmatAdd (cmatMul A C) (cmatMul B C) := by
  apply cmat_eq
  · intro i j
    simp [cmatMul, cmatAdd, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Finset.sum_add_distrib]
    ring
  · intro i j
    simp [cmatMul, cmatAdd, Matrix.mul_apply, Matrix.add_apply,
      Finset.sum_add_distrib]
    ring

/-- `cmatMul` distributes over `cmatAdd` on the right. -/
theorem cmatMul_add_right (A B C : CMat 16) :
    cmatMul A (cmatAdd B C) = cmatAdd (cmatMul A B) (cmatMul A C) := by
  apply cmat_eq
  · intro i j
    simp [cmatMul, cmatAdd, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Finset.sum_add_distrib]
    ring
  · intro i j
    simp [cmatMul, cmatAdd, Matrix.mul_apply, Matrix.add_apply,
      Finset.sum_add_distrib]
    ring

/-! ## Small sum helpers -/

/-- A double indicator over one index collapses to an equality test. -/
theorem sum_double_ite (a b : Fin 16) (c : ℚ) :
    (∑ k : Fin 16, (if a = k ∧ b = k then c else 0)) = if a = b then c else 0 := by
  split
  · rename_i h
    subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk
      exact if_neg (fun hc : a = k ∧ a = k => hk hc.1.symm)
    · simp
  · rename_i h
    rw [Finset.sum_eq_zero (fun k _ =>
      if_neg (fun hc : a = k ∧ b = k => h (hc.1.trans hc.2.symm)))]

/-- Multiplication of two conditional scalars is the conditional product. -/
theorem ite_mul_ite (p q : Prop) [Decidable p] [Decidable q] (x y : ℚ) :
    ((if p then x else 0) * (if q then y else 0)) = if p ∧ q then x * y else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Product of two position indicators summed over the shared index. -/
theorem sum_pair_prod_ite (a b c d : Fin 16) (i j : Fin 16) (x y : ℚ) :
    (∑ k : Fin 16, (if a = i ∧ b = k then x else 0) * (if c = k ∧ d = j then y else 0))
      = if a = i ∧ b = c ∧ d = j then x * y else 0 := by
  split
  · rename_i h
    obtain ⟨ha, hbc, hd⟩ := h
    rw [Finset.sum_eq_single b]
    · rw [if_pos ⟨ha, rfl⟩, if_pos ⟨hbc.symm, hd⟩]
    · intro k _ hk
      rw [if_neg (fun hc : a = i ∧ b = k => hk hc.2.symm)]
      exact zero_mul _
    · simp
  · rename_i h
    have hne : ∀ k : Fin 16, ¬((a = i ∧ b = k) ∧ (c = k ∧ d = j)) := by
      intro k hc
      exact h ⟨hc.1.1, hc.1.2.trans hc.2.1.symm, hc.2.2⟩
    rw [Finset.sum_eq_zero (fun k _ => by rw [ite_mul_ite]; exact if_neg (hne k))]

/-- A pair position indicator summed over both coordinates picks out the entry. -/
theorem sum_pair_ite' (a b : Fin 16) (f : Fin 16 → Fin 16 → ℚ) :
    (∑ i : Fin 16, ∑ j : Fin 16, (if a = i ∧ b = j then f i j else 0)) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      exact if_neg (fun hc : a = a ∧ b = j => hj hc.2.symm)
    · exact fun h => absurd h (Finset.mem_univ a)
  · intro i _ hi
    rw [Finset.sum_eq_zero (fun j _ =>
      if_neg (fun hc : a = i ∧ b = j => hi hc.1.symm))]

theorem list_sum_congr {l1 l2 : List ℚ} (h : l1 = l2) : l1.sum = l2.sum := by rw [h]

theorem list_map_congr (f g : SparseEntry → ℚ) (l : List SparseEntry)
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : f a = g a := h a (by simp)
    rw [List.map_cons, List.map_cons, ha, ih (fun x hx => h x (by simp [hx]))]

theorem list_mul_sum (b : ℚ) (l : List ℚ) : b * l.sum = (l.map (b * ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, mul_add, ih]

theorem list_sum_add_maps (A B C : SparseEntry → ℚ) (t : List SparseEntry)
    (h : ∀ x ∈ t, A x + B x = C x) :
    (t.map A).sum + (t.map B).sum = (t.map C).sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have h1 : A a + B a = C a := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, h1, h2]
    ring

/-! ## Materialisation lemmas -/

theorem smatOf_nil : smatOf [] = 0 := by
  apply cmat_eq
  · intro i j
    simp [smatOf]
  · intro i j
    simp [smatOf]

theorem smatOf_append (s t : Sparse16) : smatOf (s ++ t) = cmatAdd (smatOf s) (smatOf t) := by
  apply cmat_eq
  · intro i j
    simp only [smatOf, cmatAdd, List.map_append, List.sum_append]
  · intro i j
    simp only [smatOf, cmatAdd, List.map_append, List.sum_append]

theorem smatOf_cons (e : SparseEntry) (s : Sparse16) :
    smatOf (e :: s) = cmatAdd (smatOf [e]) (smatOf s) := by
  have h : [e] ++ s = e :: s := by simp
  rw [← h, smatOf_append]

theorem innerQ_comm (A B : CMat 16) : innerQ A B = innerQ B A := by
  simp [innerQ, mul_comm]

/-- Frobenius pairing of a materialised sparse matrix against a dense one. -/
theorem innerQ_smatOf_left (s : Sparse16) (A : CMat 16) :
    innerQ (smatOf s) A
      = (s.map fun e => e.2.1 * A.1 e.1.1 e.1.2 + e.2.2 * A.2 e.1.1 e.1.2).sum := by
  induction s with
  | nil => simp [smatOf, innerQ]
  | cons e t ih =>
    rw [smatOf_cons, cmatAdd_eq_add, innerQ_add_left, ih]
    have hs : innerQ (smatOf [e]) A
        = e.2.1 * A.1 e.1.1 e.1.2 + e.2.2 * A.2 e.1.1 e.1.2 := by
      simp [smatOf, innerQ, Matrix.of_apply, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero,
        sum_pair_ite' e.1.1 e.1.2 (fun i j =>
          (if e.1.1 = i ∧ e.1.2 = j then e.2.1 else (0 : ℚ)) * A.1 i j
            + (if e.1.1 = i ∧ e.1.2 = j then e.2.2 else (0 : ℚ)) * A.2 i j)]
    rw [hs]
    simp [List.map_cons, List.sum_cons]

theorem innerQ_smatOf_right (A : CMat 16) (s : Sparse16) :
    innerQ A (smatOf s)
      = (s.map fun e => A.1 e.1.1 e.1.2 * e.2.1 + A.2 e.1.1 e.1.2 * e.2.2).sum := by
  rw [innerQ_comm, innerQ_smatOf_left]
  exact list_sum_congr (list_map_congr _ _ _ (fun e _ => by ring))

/-- Frobenius pairing of two materialised sparse matrices, as a double list sum. -/
theorem sparsePair_eq (s t : Sparse16) :
    innerQ (smatOf s) (smatOf t)
      = (s.map fun e => (t.map fun f =>
          if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.1 * f.2.1 + e.2.2 * f.2.2 else 0).sum).sum := by
  rw [innerQ_smatOf_left]
  exact list_sum_congr (list_map_congr _ _ _ (fun e _ => by
    have h1 : e.2.1 * (smatOf t).1 e.1.1 e.1.2
        = (t.map fun f => if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.1 * f.2.1 else 0).sum := by
      rw [list_mul_sum]
      exact list_sum_congr (list_map_congr _ _ _ (fun f _ => by
        by_cases h : e.1.1 = f.1.1 ∧ e.1.2 = f.1.2
        · simp [h]
        · simp [h]))
    have h2 : e.2.2 * (smatOf t).2 e.1.1 e.1.2
        = (t.map fun f => if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.2 * f.2.2 else 0).sum := by
      rw [list_mul_sum]
      exact list_sum_congr (list_map_congr _ _ _ (fun f _ => by
        by_cases h : e.1.1 = f.1.1 ∧ e.1.2 = f.1.2
        · simp [h]
        · simp [h]))
    have h3 : (t.map (fun f => if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.1 * f.2.1 else 0)).sum
        + (t.map (fun f => if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.2 * f.2.2 else 0)).sum
        = (t.map (fun f =>
            if e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 then e.2.1 * f.2.1 + e.2.2 * f.2.2 else 0)).sum :=
      list_sum_add_maps _ _ _ t (fun f _ => by
        by_cases h : e.1.1 = f.1.1 ∧ e.1.2 = f.1.2
        · simp [h]
        · simp [h])
    rw [h1, h2, ← h3]))

/-! ## Sparse product -/

/-- The sparse product of two entries. -/
def prodEntry (e f : SparseEntry) : SparseEntry :=
  ((e.1.1, f.1.2), (e.2.1 * f.2.1 - e.2.2 * f.2.2, e.2.1 * f.2.2 + e.2.2 * f.2.1))

/-- One sparse row times a sparse matrix. -/
def rowSprod (e : SparseEntry) (t : Sparse16) : Sparse16 :=
  (t.map fun f => if e.1.2 = f.1.1 then [prodEntry e f] else ([] : Sparse16)).flatten

/-- Sparse matrix product; keeps multiplicities (no aggregation). -/
def sprod (s t : Sparse16) : Sparse16 := s.flatMap fun e => rowSprod e t

/-- Singleton-times-singleton sparse product. -/
theorem smatOf_row_sing (e f : SparseEntry) :
    cmatMul (smatOf [e]) (smatOf [f])
      = smatOf (if e.1.2 = f.1.1 then [prodEntry e f] else ([] : Sparse16)) := by
  apply cmat_eq
  · intro i j
    have hlhs : (cmatMul (smatOf [e]) (smatOf [f])).1 i j
        = if e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
            then e.2.1 * f.2.1 - e.2.2 * f.2.2 else 0 := by
      simp only [smatOf, cmatMul, Matrix.mul_apply, Matrix.sub_apply,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      rw [sum_pair_prod_ite e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.1 f.2.1,
        sum_pair_prod_ite e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.2 f.2.2]
      by_cases h : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    have hrhs : (smatOf (if e.1.2 = f.1.1 then [prodEntry e f] else ([] : Sparse16))).1 i j
        = if e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
            then e.2.1 * f.2.1 - e.2.2 * f.2.2 else 0 := by
      by_cases hcol : e.1.2 = f.1.1
      · rw [if_pos hcol]
        simp only [smatOf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          add_zero, prodEntry]
        by_cases h : e.1.1 = i ∧ f.1.2 = j
        · have hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j := ⟨h.1, hcol, h.2⟩
          rw [if_pos h, if_pos hc]
        · rw [if_neg h]
          exact (if_neg (fun hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j =>
            h ⟨hc.1, hc.2.2⟩)).symm
      · rw [if_neg hcol, smatOf_nil,
          if_neg (fun hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j => hcol hc.2.1)]
        rfl
    rw [hlhs, hrhs]
  · intro i j
    have hlhs : (cmatMul (smatOf [e]) (smatOf [f])).2 i j
        = if e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
            then e.2.1 * f.2.2 + e.2.2 * f.2.1 else 0 := by
      simp only [smatOf, cmatMul, Matrix.mul_apply, Matrix.add_apply,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      rw [sum_pair_prod_ite e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.1 f.2.2,
        sum_pair_prod_ite e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.2 f.2.1]
      by_cases h : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    have hrhs : (smatOf (if e.1.2 = f.1.1 then [prodEntry e f] else ([] : Sparse16))).2 i j
        = if e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j
            then e.2.1 * f.2.2 + e.2.2 * f.2.1 else 0 := by
      by_cases hcol : e.1.2 = f.1.1
      · rw [if_pos hcol]
        simp only [smatOf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          add_zero, prodEntry]
        by_cases h : e.1.1 = i ∧ f.1.2 = j
        · have hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j := ⟨h.1, hcol, h.2⟩
          rw [if_pos h, if_pos hc]
        · rw [if_neg h]
          exact (if_neg (fun hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j =>
            h ⟨hc.1, hc.2.2⟩)).symm
      · rw [if_neg hcol, smatOf_nil,
          if_neg (fun hc : e.1.1 = i ∧ e.1.2 = f.1.1 ∧ f.1.2 = j => hcol hc.2.1)]
        rfl
    rw [hlhs, hrhs]

/-- Singleton sparse row times a sparse matrix. -/
theorem smatOf_row_mul (e : SparseEntry) (t : Sparse16) :
    cmatMul (smatOf [e]) (smatOf t) = smatOf (rowSprod e t) := by
  induction t with
  | nil =>
    simp only [rowSprod, List.map_nil, List.flatten_nil, smatOf_nil, cmatMul,
      Matrix.mul_zero, Matrix.sub_apply, Matrix.add_apply]
    simp
  | cons f t ih =>
    rw [smatOf_cons f t, cmatMul_add_right, smatOf_row_sing, ih, ← smatOf_append]
    simp only [rowSprod, List.map_cons, List.flatten_cons]

/-- The sparse product materialises to the dense matrix product. -/
theorem smatOf_prod (s t : Sparse16) : cmatMul (smatOf s) (smatOf t) = smatOf (sprod s t) := by
  induction s with
  | nil =>
    simp only [sprod, List.flatMap_nil, smatOf_nil, cmatMul, Matrix.zero_mul,
      Matrix.sub_apply, Matrix.add_apply]
    simp
  | cons e s ih =>
    rw [smatOf_cons e s, cmatMul_add, smatOf_row_mul, ih, ← smatOf_append]
    simp only [sprod, List.flatMap_cons]

/-! ## The bilinear cache -/

/-- Sparse cache of the 16 number-conserving bilinears `bil i j` (all real). -/
def bilCache : Fin 4 → Fin 4 → Sparse16
  | 0, 0 => [E 1 1 1 0, E 3 3 1 0, E 5 5 1 0, E 7 7 1 0, E 9 9 1 0, E 11 11 1 0, E 13 13 1 0, E 15 15 1 0]
  | 0, 1 => [E 1 2 1 0, E 5 6 1 0, E 9 10 1 0, E 13 14 1 0]
  | 0, 2 => [E 1 4 1 0, E 3 6 (-1) 0, E 9 12 1 0, E 11 14 (-1) 0]
  | 0, 3 => [E 1 8 1 0, E 3 10 (-1) 0, E 5 12 (-1) 0, E 7 14 1 0]
  | 1, 0 => [E 2 1 1 0, E 6 5 1 0, E 10 9 1 0, E 14 13 1 0]
  | 1, 1 => [E 2 2 1 0, E 3 3 1 0, E 6 6 1 0, E 7 7 1 0, E 10 10 1 0, E 11 11 1 0, E 14 14 1 0, E 15 15 1 0]
  | 1, 2 => [E 2 4 1 0, E 3 5 1 0, E 10 12 1 0, E 11 13 1 0]
  | 1, 3 => [E 2 8 1 0, E 3 9 1 0, E 6 12 (-1) 0, E 7 13 (-1) 0]
  | 2, 0 => [E 4 1 1 0, E 6 3 (-1) 0, E 12 9 1 0, E 14 11 (-1) 0]
  | 2, 1 => [E 4 2 1 0, E 5 3 1 0, E 12 10 1 0, E 13 11 1 0]
  | 2, 2 => [E 4 4 1 0, E 5 5 1 0, E 6 6 1 0, E 7 7 1 0, E 12 12 1 0, E 13 13 1 0, E 14 14 1 0, E 15 15 1 0]
  | 2, 3 => [E 4 8 1 0, E 5 9 1 0, E 6 10 1 0, E 7 11 1 0]
  | 3, 0 => [E 8 1 1 0, E 10 3 (-1) 0, E 12 5 (-1) 0, E 14 7 1 0]
  | 3, 1 => [E 8 2 1 0, E 9 3 1 0, E 12 6 (-1) 0, E 13 7 (-1) 0]
  | 3, 2 => [E 8 4 1 0, E 9 5 1 0, E 10 6 1 0, E 11 7 1 0]
  | 3, 3 => [E 8 8 1 0, E 9 9 1 0, E 10 10 1 0, E 11 11 1 0, E 12 12 1 0, E 13 13 1 0, E 14 14 1 0, E 15 15 1 0]

instance decBilEntries : Decidable (∀ (i j : Fin 4) (x y : Fin 16),
    bil i j x y = (smatOf (bilCache i j)).1 x y
      ∧ (smatOf (bilCache i j)).2 x y = 0) :=
  @Nat.decidableForallFin 4
    (fun i => ∀ j : Fin 4, ∀ x : Fin 16, ∀ y : Fin 16,
      bil i j x y = (smatOf (bilCache i j)).1 x y
        ∧ (smatOf (bilCache i j)).2 x y = 0)
    (fun i => @Nat.decidableForallFin 4
      (fun j => ∀ x : Fin 16, ∀ y : Fin 16,
        bil i j x y = (smatOf (bilCache i j)).1 x y
          ∧ (smatOf (bilCache i j)).2 x y = 0)
      (fun j => @Nat.decidableForallFin 16
        (fun x => ∀ y : Fin 16,
          bil i j x y = (smatOf (bilCache i j)).1 x y
            ∧ (smatOf (bilCache i j)).2 x y = 0)
        (fun x => @Nat.decidableForallFin 16
          (fun y => bil i j x y = (smatOf (bilCache i j)).1 x y
            ∧ (smatOf (bilCache i j)).2 x y = 0)
          (fun y => inferInstance))))

/-- The bilinear cache agrees with the original definition, entrywise. -/
theorem bil_entries : ∀ (i j : Fin 4) (x y : Fin 16),
    bil i j x y = (smatOf (bilCache i j)).1 x y
      ∧ (smatOf (bilCache i j)).2 x y = 0 := by
  decide

/-- The bilinear cache agrees with the original bilinear operator. -/
theorem bil_eq_smatOf (i j : Fin 4) : (bil i j, (0 : RMat 16)) = smatOf (bilCache i j) := by
  apply cmat_eq
  · intro x y
    exact (bil_entries i j x y).1
  · intro x y
    show (0 : RMat 16) x y = (smatOf (bilCache i j)).2 x y
    rw [(bil_entries i j x y).2]

end DQMC.UVJGram
