module

public import CFSG.RankThree.PartOne.S12.PushingUp
import CFSG.Quasithin.Background.BlueprintB2Thompson

namespace CFSG.CGT.PushingUp
open CFSG
open CFSG.Quasithin
open CFSG.RankThree.PartOne
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_omegaOneCenterIn_iff {P : Subgroup G} {z : G} :
    z ∈ omegaOneCenterIn P ↔ z ∈ P ∧ (∀ k ∈ P, k * z = z * k) ∧ z ^ 2 = 1 := by
  have h : omegaOneCenterIn P = BlueprintB2.centerTorsion 2 P :=
    (BlueprintB2.centerTorsion_eq_closure 2 P).symm
  rw [h]
  exact BlueprintB2.mem_centerTorsion_iff

end CFSG.CGT.PushingUp

namespace CFSG.RankThree.PartOne.Sec15Final
open scoped commutatorElement
open CFSG
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem elemThompson_le_pushingUpS (P : Subgroup G) :
    elemThompson P 2 ≤ (pushingUpS P).subgroupOf P := by
  intro x hx
  rw [Subgroup.mem_subgroupOf, CGT.PushingUp.mem_pushingUpS_iff]
  refine ⟨x.2, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  have hc := (BlueprintB2.mem_elemThompsonCenterTorsion_iff_centralizer.mp he).1
  exact (congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hc x hx)).symm

end CFSG.RankThree.PartOne.Sec15Final
