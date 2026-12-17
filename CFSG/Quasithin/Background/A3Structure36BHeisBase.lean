
module

public import CFSG.LocalAnalysis.SectionRank.Ccomm.Centralization
public import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic_2

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Quasithin.A36B

open scoped commutatorElement
open CFSG.SectionRank.Ccomm

theorem le_center_of_isCyclic_normal {X : Type*} [Group X] [Group.IsPerfect X] {N : Subgroup X}
    [N.Normal] (hN : IsCyclic ↥N) : N ≤ Subgroup.center X := by
  have h := perfect_hom_eq_one_of_range_comm (MulAut.conjNormal : X →* MulAut ↥N)
    (fun a _ b _ => mulAut_comm_of_isCyclic a b)
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  have h2 := congrArg (fun f : X →* MulAut ↥N => ((f g ⟨n, hn⟩ : ↥N) : X)) h
  simp only [MulAut.conjNormal_apply, MonoidHom.one_apply, MulAut.one_apply] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

variable {X : Type} [Group X]

end CFSG.Quasithin.A36B
