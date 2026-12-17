module

public import CFSG.GH74.GLS.IVK.Proofs2.GHInvAutRank
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.GH74.GLS.IVK.GHInv

open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)

theorem hOut_of_card_outer_le_two {L : Type} [Group L] [Finite L] (h : Nat.card (Outer L) ≤ 2) :
    ∀ E : Subgroup (Outer L), (∀ e ∈ E, e * e = 1) → Nat.card E ≤ 2 ^ 1 := by
  intro E _
  have hfin : Finite (MulAut L) :=
    Finite.of_injective (fun f : MulAut L => (f : L → L)) DFunLike.coe_injective
  have : Finite (Outer L) := inferInstanceAs (Finite (MulAut L ⧸ inner L))
  have := Nat.card_le_card_of_injective E.subtype E.subtype_injective
  simpa using this.trans h

end CFSG.GH74.GLS.IVK.GHInv
