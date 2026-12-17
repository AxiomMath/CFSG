module

public import CFSG.HardMathSupport.Solomon.Coordinator.I27_1Fam
public import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
public import CFSG.HardMathSupport.Timmesfeld.Coordinator.LocalThreeSporadicRank
public import CFSG.Monster.B.TwoA.Base.ElemAut
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.HardMathSupport.Solomon.Proving

open CFSG.ComponentClassification.OuterAutomorphisms

theorem i271Fi22Aut_of_tables
    (hOut : CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo)
    (hOrd : CFSG.HardMathSupport.Solomon.Coordinator.SporadicOrdersTable)
    (hsimp : IsSimpleGroup (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.Fi22).Group) :
    CFSG.HardMathSupport.Solomon.Coordinator.I271Fi22Aut := by
  intro Y _ _ hY
  obtain ⟨e⟩ : Nonempty (Y ≃* (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.Fi22).Group) := hY
  have hsimpY : IsSimpleGroup Y := by
    have := hsimp
    exact MulEquiv.isSimpleGroup e
  have := hsimpY
  have hcardY : Nat.card Y = 64561751654400 := by
    have hF := hOrd TauCeti.SporadicName.Fi22
    rw [Nat.card_congr e.toEquiv]
    exact hF.trans rfl
  have hnab : ∃ a b : Y, a * b ≠ b * a := by
    apply exists_noncomm_of_simple_not_prime
    rw [hcardY]
    norm_num
  have hcenter : Subgroup.center Y = ⊥ := center_eq_bot_of_nonabelian hnab
  have hout : Nat.card (Outer Y) ≤ 2 :=
    hOut Y hsimpY hnab TauCeti.SporadicName.Fi22 ⟨e⟩
  have hmul : Nat.card (MulAut Y) = Nat.card Y * Nat.card (Outer Y) :=
    fi22_card_mulAut hcenter
  have hcpos : 0 < Nat.card (Outer Y) := Nat.card_pos
  have hc12 : Nat.card (Outer Y) = 1 ∨ Nat.card (Outer Y) = 2 := by omega
  have hc5 : Nat.Coprime 5 (Nat.card (Outer Y)) := by
    rcases hc12 with h | h <;> rw [h] <;> norm_num
  have hdiv : Nat.card (MulAut Y) = 25 * (2582470066176 * Nat.card (Outer Y)) := by
    rw [hmul, hcardY]
    ring
  have hcop : Nat.Coprime 5 (2582470066176 * Nat.card (Outer Y)) :=
    Nat.Coprime.mul_right (by norm_num) hc5
  unfold CFSG.Open.pRank
  refine csSup_le' ?_
  rintro k ⟨E, -, -, hE⟩
  have hd : 5 ^ k ∣ Nat.card (MulAut Y) := by
    rw [← hE]
    exact Subgroup.card_subgroup_dvd_card E
  rw [hdiv] at hd
  have h25 : 5 ^ k ∣ 25 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left k hcop) hd
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num] at h25
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h25

end CFSG.HardMathSupport.Solomon.Proving
