module

public import Mathlib.GroupTheory.PGroup
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.ComplementConjugacy
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Cardinalities
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

public section

namespace CFSG.CGT.PushingUpLit.CGT6

open scoped commutatorElement

universe u

theorem thompson_p_times_perfect
    {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q B : Subgroup G)
    (hPp : IsPGroup p P) (hBp : IsPGroup p B) (hQ : ⁅Q, Q⁆ = Q)
    (hPB : P ≤ Subgroup.normalizer (B : Set G))
    (hQB : Q ≤ Subgroup.normalizer (B : Set G))
    (hPQ : ⁅P, Q⁆ = ⊥)
    (hfixed : B ⊓ Subgroup.centralizer (P : Set G) ≤ Subgroup.centralizer (Q : Set G)) :
    ⁅B, Q⁆ = ⊥ := by
  classical
  induction hcard : Nat.card B using Nat.strong_induction_on generalizing B with
  | ind n ih =>
      by_cases hBbot : B = ⊥
      · simp [hBbot]
      let U : Subgroup G := ⁅B, P⁆
      have hUleB : U ≤ B :=
        (Subgroup.le_normalizer_iff_commutator_le_left).mp hPB
      have hUltB : U < B := by
        simpa [U] using
          (GorensteinWalter.SchurZassenhaus.commutator_lt_of_pGroups B P hBp hPp hPB hBbot)
      have hUcard : Nat.card U < n := by
        rw [← hcard]
        exact natCard_lt_of_subgroup_lt hUltB
      have hUp : IsPGroup p U := hBp.to_le hUleB
      have hPnormU : P ≤ Subgroup.normalizer (U : Set G) := by
        simpa [U] using Subgroup.normalizer_commutator_ge_right B P
      have hQnormU : Q ≤ Subgroup.normalizer (U : Set G) :=
        normalizes_commutator_of_commute hQB hPQ
      have hfixedU : U ⊓ Subgroup.centralizer (P : Set G) ≤
          Subgroup.centralizer (Q : Set G) := by
        intro x hx
        exact hfixed ⟨hUleB hx.1, hx.2⟩
      have hUQ : ⁅U, Q⁆ = ⊥ :=
        ih (Nat.card U) hUcard (B := U) hUp hPnormU hQnormU hfixedU rfl
      have hPQB : ⁅⁅P, Q⁆, B⁆ = ⊥ := by simp [hPQ]
      have hQBP : ⁅⁅Q, B⁆, P⁆ = ⊥ :=
        Subgroup.commutator_commutator_eq_bot_of_rotate hUQ hPQB
      have hBQcentP : ⁅B, Q⁆ ≤ Subgroup.centralizer (P : Set G) := by
        have h := (Subgroup.commutator_eq_bot_iff_le_centralizer).mp hQBP
        simpa [Subgroup.commutator_comm] using h
      have hBQleB : ⁅B, Q⁆ ≤ B :=
        (Subgroup.le_normalizer_iff_commutator_le_left).mp hQB
      have hBQcentQ : ⁅B, Q⁆ ≤ Subgroup.centralizer (Q : Set G) :=
        (le_inf hBQleB hBQcentP).trans hfixed
      have hdouble : ⁅⁅B, Q⁆, Q⁆ = ⊥ :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer).mpr hBQcentQ
      have h1 : ⁅⁅Q, B⁆, Q⁆ = ⊥ := by rw [Subgroup.commutator_comm Q B]; exact hdouble
      have h2 : ⁅⁅Q, Q⁆, B⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h1 hdouble
      rw [hQ] at h2
      rw [Subgroup.commutator_comm]
      exact h2

end CFSG.CGT.PushingUpLit.CGT6
