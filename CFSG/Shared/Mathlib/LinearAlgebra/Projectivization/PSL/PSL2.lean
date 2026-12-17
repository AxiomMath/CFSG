module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
open Matrix
open scoped commutatorElement
variable {k : Type*} [Field k] [Finite k]

omit [Finite k] in
public theorem sl2_isSimpleGroup_of_charTwo [CharP k 2] (h4 : 4 ≤ Nat.card k) :
    IsSimpleGroup (SpecialLinearGroup (Fin 2) k) := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hc : Subgroup.center (SpecialLinearGroup (Fin 2) k) = ⊥ := by
    refine eq_bot_iff.mpr fun A hA => ?_
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    rw [Fintype.card_fin] at hr
    have h5 : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
    have hr1 : r = 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
    subst hr1
    rw [Subgroup.mem_bot]
    ext i j
    have := congrFun (congrFun hrA i) j
    simpa [Matrix.scalar_apply, Matrix.one_apply] using this.symm
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) k) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
  have e : SpecialLinearGroup (Fin 2) k ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) k :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hc.symm)
  exact e.isSimpleGroup

end CFSG.LocalAnalysis.EvenBN.Common
