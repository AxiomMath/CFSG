module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Invariant

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

public theorem card_mulAut_eq_of_center_bot {X : Type*} [Group X] [Finite X]
    (hc : Subgroup.center X = ⊥) : Nat.card (MulAut X) = Nat.card (Outer X) * Nat.card X := by
  have : Finite (MulAut X) := finite_mulAut_of_finite X
  have hinj : Function.Injective (MulAut.conj : X →* MulAut X) := by
    refine (MonoidHom.ker_eq_bot_iff _).1 (eq_bot_iff.2 fun x hx => ?_)
    have hcentral : x ∈ Subgroup.center X := by
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      have hconj := congrArg (fun f : MulAut X => f y) hx
      change x * y * x⁻¹ = y at hconj
      have heq := congrArg (fun z : X => z * x) hconj
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using heq.symm
    rw [hc] at hcentral
    exact hcentral
  have h1 : Nat.card (inner X) = Nat.card X :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner X), h1]

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

namespace CFSG.Quasithin.S143.InspW2
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
variable {L : Type} [Group L]

public theorem card_outer_le_of_card_aut [Finite L] (hZ : Subgroup.center L = ⊥) {k : ℕ}
    (h : Nat.card (MulAut L) ≤ k * Nat.card L) : Nat.card (Outer L) ≤ k := by
  have h1 := Subgroup.card_mul_index (CFSG.ComponentClassification.OuterAutomorphisms.inner L)
  have h2 : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.inner L) =
      Nat.card (L ⧸ Subgroup.center L) := by
    unfold CFSG.ComponentClassification.OuterAutomorphisms.inner
    rw [← qtwoDB40_ker_conj]
    exact (Nat.card_congr
      (QuotientGroup.quotientKerEquivRange (MulAut.conj : L →* MulAut L)).toEquiv).symm
  have h2' : Nat.card (L ⧸ Subgroup.center L) = Nat.card L := by
    rw [hZ]
    exact Nat.card_congr (QuotientGroup.quotientBot (G := L)).toEquiv
  rw [h2'] at h2
  have h4 : (CFSG.ComponentClassification.OuterAutomorphisms.inner L).index =
      Nat.card (Outer L) := rfl
  rw [h2, h4] at h1
  have hpos : 0 < Nat.card L := Nat.card_pos
  rw [← h1] at h
  exact Nat.le_of_mul_le_mul_left (by linarith) hpos

end CFSG.Quasithin.S143.InspW2
