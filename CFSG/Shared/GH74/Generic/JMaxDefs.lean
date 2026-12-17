module

public import CFSG.GH74.Generic.JMaxDefs
import CFSG.Mathlib.GroupTheory.IsSubnormal

namespace CFSG.GH74.Generic.BProg.B2.GHTrichotomy
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.BProg
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open Subgroup

public theorem ofLieType_of_lieModel {X : Type} [Group X] (hs : IsSimpleGroup X)
    (hn : ∃ a b : X, a * b ≠ b * a) {t : StatedLieTag} {n p f : ℕ} (h : LieModel X t n p f) :
    OfLieType X := by
  have hc : center X = ⊥ := center_eq_bot_of_simple' hs hn
  let e : X ≃* X ⧸ center X :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hc.symm)
  exact ⟨t, n, p, f, LieModel.of_mulEquiv e h⟩

end CFSG.GH74.Generic.BProg.B2.GHTrichotomy
