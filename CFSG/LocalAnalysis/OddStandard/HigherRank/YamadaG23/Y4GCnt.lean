module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem y4_card_le_relIndex_mul {F C N : Subgroup G} (hC : C ≤ F) (_hN : N ≤ F) :
    Nat.card C ≤ N.relIndex F * Nat.card ↥(C ⊓ N) := by
  have hcardC : Nat.card ↥C = N.relIndex C * Nat.card ↥(C ⊓ N) := by
    rw [← Subgroup.relIndex_mul_card N C, inf_comm]
  have hle : N.relIndex C ≤ N.relIndex F :=
    Subgroup.relIndex_le_of_le_right hC (Quasithin.Stroth.s1_relIndex_ne_zero N F)
  calc Nat.card ↥C = N.relIndex C * Nat.card ↥(C ⊓ N) := hcardC
    _ ≤ N.relIndex F * Nat.card ↥(C ⊓ N) := Nat.mul_le_mul_right _ hle

end CFSG.OddStandard.HigherRank.YamadaG23
