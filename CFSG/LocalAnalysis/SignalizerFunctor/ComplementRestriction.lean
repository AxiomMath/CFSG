module

public import CFSG.LocalAnalysis.SignalizerFunctor.HallTransport

public section

universe groupUniverse

namespace CFSG.SignalizerFunctor.Helpers

variable {GroupType : Type groupUniverse} [Group GroupType]

theorem normal_subgroupOf_sup_complement (normal other : Subgroup GroupType) [normal.Normal]
    (disjoint : Disjoint normal other) :
    (normal.subgroupOf (normal ⊔ other)).IsComplement' (other.subgroupOf (normal ⊔ other)) := by
  let : (normal.subgroupOf (normal ⊔ other)).Normal := inferInstance
  apply complement_of_normal_sup_disjoint
  · rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right]
    exact Subgroup.subgroupOf_self _
  · apply disjoint_iff.mpr
    apply le_antisymm _ bot_le
    intro element member
    have ambient_member : element.val ∈ normal ⊓ other := member
    rw [disjoint.eq_bot] at ambient_member
    exact Subtype.ext ambient_member

theorem commutative_subgroupOf (parent normal : Subgroup GroupType)
    (commutative : IsMulCommutative normal) : IsMulCommutative (normal.subgroupOf parent) := by
  let := commutative
  apply isMulCommutative_iff.mpr
  intro first second
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun element : normal => (element : GroupType))
    (mul_comm' (⟨first.val.val, first.property⟩ : normal)
      (⟨second.val.val, second.property⟩ : normal))

end CFSG.SignalizerFunctor.Helpers
