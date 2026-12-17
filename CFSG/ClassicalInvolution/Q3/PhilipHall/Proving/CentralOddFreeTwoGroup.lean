module

public import CFSG.Open.ClassicalInvolutionTheoremMilestoneDefs
public import CFSG.Open.GeneralizedFittingSelfCentralizingMilestoneDefs

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Proving

open CFSG.Open

theorem eq_bot_of_normal_odd_of_classicalInvolutionOddCore_eq_bot {Y : Type} [Group Y]
    (hO : classicalInvolutionOddCore Y = ⊥) {N : Subgroup Y} (hN : N.Normal)
    (ho : Odd (Nat.card N)) : N = ⊥ := by
  have hle : N ≤ classicalInvolutionOddCore Y :=
    le_sSup (s := {N : Subgroup Y | N.Normal ∧ Odd (Nat.card N)}) ⟨hN, ho⟩
  rw [hO, le_bot_iff] at hle
  exact hle

theorem isPGroup_two_genFittingFitting {Y : Type} [Group Y] [Finite Y]
    (hO : classicalInvolutionOddCore Y = ⊥) (hF : genFittingFitting Y ≤ Subgroup.center Y) :
    IsPGroup 2 (genFittingFitting Y) :=
  isPGroup_two_of_le_center_of_classicalInvolutionOddCore_eq_bot hO hF

theorem genFittingFitting_ne_bot_of_not_le {Y : Type} [Group Y] {L : Subgroup Y}
    (h : ¬ genFittingFitting Y ≤ L) : genFittingFitting Y ≠ ⊥ := by
  intro hb
  apply h
  rw [hb]
  exact bot_le

end CFSG.ClassicalInvolution.Q3.PhilipHall.Proving

end
