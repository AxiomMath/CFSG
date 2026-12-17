module

public import CFSG.Foundations.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import TauCeti.GroupTheory.DerivedCentralQuotient

namespace CFSG.GH74.QTGen4.DSGen4

public theorem isQuasisimple_of_mulEquiv_alt5 {H : Type} [Group H]
    (e : H ≃* alternatingGroup (Fin 5)) : CFSG.IsQuasisimple H := by
  have : Group.IsPerfect (alternatingGroup (Fin 5)) := isPerfect_alternatingGroup_five
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup H := e.isSimpleGroup
  have : Group.IsPerfect H :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hc : Subgroup.center H = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center H) with h | h
    · exact h
    · exact absurd (Subgroup.center_eq_top_iff.mp h) (Group.IsPerfect.not_isMulCommutative H)
  have hsimp : IsSimpleGroup (H ⧸ Subgroup.center H) :=
    MulEquiv.isSimpleGroup ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot)
  have := hsimp
  have hnc : ∃ a b : H ⧸ Subgroup.center H, a * b ≠ b * a := by
    by_contra hcon
    push Not at hcon
    exact Group.IsPerfect.not_isMulCommutative (H ⧸ Subgroup.center H) ⟨⟨fun a b => hcon a b⟩⟩
  unfold CFSG.IsQuasisimple
  exact ⟨inferInstance, hsimp, hnc⟩

end CFSG.GH74.QTGen4.DSGen4
