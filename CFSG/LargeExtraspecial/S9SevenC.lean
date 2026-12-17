module

public import CFSG.LargeExtraspecial.S9TwoA
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.LargeExtraspecial.S9

open Subgroup

section Dihedral

variable {Y : Type*} [Group Y]

theorem sq_eq_one_of_commute_of_mem_closure_pair {s s' : Y} (hs : s * s = 1)
    (hs' : s' * s' = 1) {c : Y} (hc : c ∈ closure ({s, s'} : Set Y)) (hcs : c * s = s * c) :
    c * c = 1 := by
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  obtain ⟨j, rfl | rfl⟩ := exists_zpow_of_mem_closure_pair hs hs' hc
  · have h1 := conj_zpow_mul_pair hs hs' j
    have h2 : s * (s * s') ^ j * s⁻¹ = (s * s') ^ j := by
      rw [← hcs, mul_assoc, mul_inv_cancel, mul_one]
    rw [h2] at h1
    calc (s * s') ^ j * (s * s') ^ j = (s * s') ^ j * ((s * s') ^ j)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel _
  · have h1 := conj_zpow_mul_pair hs hs' j
    rw [hsi] at h1
    calc (s * s') ^ j * s * ((s * s') ^ j * s) = (s * s') ^ j * (s * (s * s') ^ j * s) := by
          group
      _ = 1 := by rw [h1, mul_inv_cancel]

end Dihedral

theorem perm_three_mem_words : ∀ σ τ π : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ →
    π = 1 ∨ π = σ ∨ π = τ ∨ π = σ * τ ∨ π = τ * σ ∨ π = σ * σ ∨ π = σ * τ * σ := by
  decide

theorem eq_top_of_not_commute {K : Subgroup (Equiv.Perm (Fin 3))} {σ τ : Equiv.Perm (Fin 3)}
    (hσ : σ ∈ K) (hτ : τ ∈ K) (hστ : σ * τ ≠ τ * σ) : K = ⊤ := by
  refine eq_top_iff.mpr fun π _ => ?_
  rcases perm_three_mem_words σ τ π hστ with h | h | h | h | h | h | h <;> rw [h]
  · exact one_mem K
  · exact hσ
  · exact hτ
  · exact mul_mem hσ hτ
  · exact mul_mem hτ hσ
  · exact mul_mem hσ hσ
  · exact mul_mem (mul_mem hσ hτ) hσ

end CFSG.LargeExtraspecial.S9
