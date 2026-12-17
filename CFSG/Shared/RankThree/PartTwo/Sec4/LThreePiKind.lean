module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData
import CFSG.RankThree.PartTwo.Sec4.LThreePiKind

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type} [Field K]

public theorem eq_of_descendAut_eq {β γ : MulAut (SpecialLinearGroup (Fin 3) K)}
    (h : descendAut 3 K β = descendAut 3 K γ) : β = γ := by
  have : Group.IsPerfect (SpecialLinearGroup (Fin 3) K) :=
    ClassicalModels.specialLinear_isPerfect_of_three_le le_rfl
  apply mulAut_eq_of_inv_mul_mem_center
  intro g
  rw [← scalars_eq_center, ← ker_proj, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one,
    ← descendAut_proj, ← descendAut_proj, h]

end CFSG.RankThree.PartTwo.KFacts
