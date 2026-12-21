import Detmc

open DQMC DQMC.UVJ
namespace Generated

theorem class0 : ¬ ∃ A B C E, Witness 0 (2) (-1) (0) ![(2), (-1), (-1)] A B C E := by
  rw [witness_iff]
  norm_num [Rung.Compatible, Region, Rung.d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class0

theorem class1 : Certified 1 (2) (-1) (0) ![(2), (-1), (-1)] ![(0), (-1/2), (-1/2)] ![(1), (0), (0)] (0) (1/2) ∧ numberShift (2) (0) (1/2) = (0) := by
  constructor
  · apply Witness.sound
    constructor
    · norm_num [Rung.Compatible]
    · constructor
      · constructor <;> norm_num [Rung.d, spinU, Fin.sum_univ_succ, Fin.forall_fin_succ]
      · norm_num
      · norm_num
      · norm_num
  · norm_num [numberShift]
#print axioms class1

theorem class2 : ¬ ∃ A B C E, Witness 2 (2) (-1) (0) ![(2), (-1), (-1)] A B C E := by
  rw [witness_iff]
  norm_num [Rung.Compatible, Region, Rung.d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class2

theorem class3 : ¬ ∃ A B C E, Witness 3 (2) (-1) (0) ![(2), (-1), (-1)] A B C E := by
  rw [witness_iff]
  norm_num [Rung.Compatible, Region, Rung.d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class3

end Generated
