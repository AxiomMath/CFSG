module

public import CFSG.LocalAnalysis.StandardType.GGHalfJoinDefs
public import CFSG.LocalAnalysis.StandardType.GGHalfWeylCentOmega
public import CFSG.LocalAnalysis.StandardType.GGHalfSlOnLevi
import CFSG.Mathlib.Algebra.Group.Commutator
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.LieType.Universal.SpecialLinear Matrix GGHalf
open scoped commutatorElement

theorem GGHalfJoin.le_range_slLower2Hom_of_perfect_of_commute {m : ℕ}
    {J : Subgroup (SpecialLinearGroup (Fin (m + 1 + 1 + 1)) F2)} (hJ : commutator ↥J = ⊤)
    (hc : ∀ g ∈ J, g * omegaBlock (m + 1 + 1) ⟨0, Nat.succ_pos _⟩ =
      omegaBlock (m + 1 + 1) ⟨0, Nat.succ_pos _⟩ * g) :
    J ≤ (slLower2Hom m).range := by
  rw [range_slLower2Hom]
  have hS : {i : Fin (m + 1 + 1 + 1) | i ≠ (⟨0, Nat.succ_pos _⟩ : Fin (m + 1 + 1)).castSucc ∧
      i ≠ (⟨0, Nat.succ_pos _⟩ : Fin (m + 1 + 1)).succ} = {i | 2 ≤ i.val} := by
    ext i
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  refine le_of_perfect_of_commutators hJ ?_
  intro g hg k hk
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_centralizer_omegaBlock m ⟨0, Nat.succ_pos _⟩ g (hc g hg)
  obtain ⟨b, hb, t, ht, rfl⟩ := mem_centralizer_omegaBlock m ⟨0, Nat.succ_pos _⟩ k (hc k hk)
  have hωs : Commute (omegaBlock (m + 1 + 1) ⟨0, Nat.succ_pos _⟩) s :=
    commute_omegaBlock_slOn (by simp) hs
  have hωt : Commute (omegaBlock (m + 1 + 1) ⟨0, Nat.succ_pos _⟩) t :=
    commute_omegaBlock_slOn (by simp) ht
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  rw [commutatorElement_central_mul (hωs.zpow_left i) (hωt.zpow_left i)
    ((Commute.refl _).zpow_zpow i j) (hωs.zpow_left j) (hωt.zpow_left j)]
  rw [hS] at hs ht
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem hs ht) (inv_mem hs)) (inv_mem ht)

end CFSG.StandardType

end
