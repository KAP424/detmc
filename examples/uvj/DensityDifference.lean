import Detmc

open DQMC DQMC.UVJ
namespace Generated

theorem class0 : Certified 0 (1) (-1) (0) ![(0), (0), (0)] ![(0), (0), (0)] ![(0), (0), (0)] (0) (1/2) ∧ numberShift (1) (0) (1/2) = (-1/2) := by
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
#print axioms class0

theorem class1 : Certified 1 (1) (-1) (0) ![(0), (0), (0)] ![(0), (0), (0)] ![(0), (0), (0)] (0) (1/2) ∧ numberShift (1) (0) (1/2) = (-1/2) := by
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

theorem class2 : Certified 2 (1) (-1) (0) ![(0), (0), (0)] ![(0), (0), (0)] ![(0), (0), (0)] (0) (1/2) ∧ numberShift (1) (0) (1/2) = (-1/2) := by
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
#print axioms class2

theorem class3 : Certified 3 (1) (-1) (0) ![(0), (0), (0)] ![(0), (0), (0)] ![(0), (0), (0)] (0) (1/2) ∧ numberShift (1) (0) (1/2) = (-1/2) := by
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
#print axioms class3

end Generated
