module

public import CFSG.Open.StatedDefs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Mathlib.Order.Hom.PowersetCard

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.Assembly.LowTwoRank
open Matrix

public theorem center_statedSL_three_eq_bot {K : Type} [Field K] [Finite K] (hK : Nat.card K % 3 = 2) :
    Subgroup.center (StatedSL 3 K) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  set e := specialLinearGroupEquivStatedSL 3 K
  obtain ⟨A, rfl⟩ := e.surjective z
  have hA : A ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K) := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    apply e.injective
    rw [map_mul, map_mul, hz (e g)]
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  have hr1 := cube_eq_one_imp hK hr
  have hA1 : A = 1 := Subtype.ext (by rw [← hrA, hr1, map_one]; rfl)
  rw [hA1, map_one]
  exact Subgroup.one_mem _

end CFSG.RankThree.PartTwo.KFacts
