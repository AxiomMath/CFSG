module

public import CFSG.Open.Defs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace GL83.I243
open CFSG.Open
open Subgroup

public theorem pCore_le_center {Q : Type*} [Group Q] [Finite Q] {p : ℕ} (hp : p.Prime)
    (hq : IsQuasisimple Q) : CFSG.pCore p Q ≤ center Q := by
  have : Fact p.Prime := ⟨hp⟩
  have : (CFSG.pCore p Q).Normal := CFSG.pCore_normal
  rcases CFSG.LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq (CFSG.pCore p Q) with h | h
  · exact h
  · exfalso
    have hpg : IsPGroup p (⊤ : Subgroup Q) := h ▸ CFSG.pCore_isPGroup
    have hnil : Group.IsNilpotent Q := (hpg.of_equiv Subgroup.topEquiv).isNilpotent
    have hperf : Group.IsPerfect Q := ⟨hq.1⟩
    have : Nontrivial (Q ⧸ center Q) := hq.2.toNontrivial
    have : Nontrivial Q := (QuotientGroup.mk'_surjective (center Q)).nontrivial
    exact Group.IsPerfect.not_isSolvable Q inferInstance

end GL83.I243
