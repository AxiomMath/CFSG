module

public import CFSG.GH74.GLS.Stage2.Local.Defs
import CFSG.GH74.GLS.Stage2.Local.Basic
import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage12
open CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {z : G} {k : Kind} {S : Subgroup G}

public theorem three_le_pRank_S (h : Stage2Ctx G z k S) : 3 ≤ CFSG.pRank 2 ↥S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS := h.sylow_top
  rw [CFSG.ABGLocalTools.isSylowOf_iff] at hS
  obtain ⟨-, hP, hdvd⟩ := hS
  rw [Subgroup.relIndex_top_right] at hdvd
  let P : Sylow 2 G := hP.toSylow hdvd
  have hPS : (P : Subgroup G) = S := rfl
  have := (CFSG.SectionRank.pRank_sylow P).2
  rw [hPS] at this
  rw [this]
  exact h.std.rank.1

end CFSG.GH74.GLS.Stage2.Final.Thm4
