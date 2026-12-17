module

public import CFSG.Foundations.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp

public theorem isQuasisimple_alternating_seven : CFSG.IsQuasisimple ↥(alternatingGroup (Fin 7)) :=
  have : IsSimpleGroup ↥(alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple (alternatingGroup_nonabelian (by norm_num))

end CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp

namespace CFSG.HardMathSupport.Cooperstein.AlternatingGeometry.E0Sub

public theorem isQuasisimple_of_alt {Y : Type} [Group Y] (e : Y ≃* alternatingGroup (Fin 6)) :
    CFSG.IsQuasisimple Y := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hp : Group.IsPerfect (alternatingGroup (Fin 6)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  have hpY : Group.IsPerfect Y :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  have f : (Y ⧸ Subgroup.center Y) ≃* alternatingGroup (Fin 6) :=
    (QuotientGroup.quotientMulEquivOfEq (center_eq_bot_of_equiv_alt6 e)).trans
      (QuotientGroup.quotientBot.trans e)
  have hnc : ∃ a b : alternatingGroup (Fin 6), a * b ≠ b * a := by
    by_contra hcon
    push Not at hcon
    have h1 : IsMulCommutative (alternatingGroup (Fin 6)) := ⟨⟨fun a b => hcon a b⟩⟩
    have := alternatingGroup.isMulCommutative_iff_card_le_three.mp h1
    simp at this
  obtain ⟨a, b, hab⟩ := hnc
  refine ⟨hpY, f.isSimpleGroup, f.symm a, f.symm b, fun h => hab ?_⟩
  simpa using congrArg f h

end CFSG.HardMathSupport.Cooperstein.AlternatingGeometry.E0Sub
