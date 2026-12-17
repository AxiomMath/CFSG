module

public import CFSG.Quasithin.Background.B1MoreElevenA
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.Quasithin.C124

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.B1Red
open scoped commutatorElement

section FStar

variable {Ω : Type*} [Group Ω] [Finite Ω]

theorem quasithinGenFitting_eq_of_two_group_quot {Y L : Subgroup Ω} (hLY : L ≤ Y)
    (hn : ∀ y ∈ Y, ∀ l ∈ L, y * l * y⁻¹ ∈ L)
    (hL : CFSG.Open.IsQuasisimple ↥L ∨ Group.IsNilpotent ↥L)
    (h2 : ∀ y ∈ Y, ∃ k : ℕ, y ^ 2 ^ k ∈ L) (hO2 : pCoreOf 2 Y = ⊥) :
    quasithinGenFitting Y = L := by
  have hmem : ∀ {x : Ω} {k : ℕ}, x ^ 2 ^ k ∈ L → Odd (orderOf x) → x ∈ L := by
    intro x k hxk ho
    have hcop : Nat.Coprime (2 ^ k) (orderOf x) :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ho)
    exact (Subgroup.zpowers_le.2 hxk) (A4.mem_zpowers_pow_of_coprime hcop)
  have hnormal : (L.subgroupOf Y).Normal :=
    (Subgroup.normal_subgroupOf_iff hLY).2 fun l y hl hy => hn y hy l hl
  apply le_antisymm
  · unfold quasithinGenFitting
    refine sup_le (sSup_le ?_) (sSup_le ?_)
    · rintro N ⟨hNY, hNn, hNnil⟩ x hx
      have hn' : ∀ y ∈ Y, ∀ z ∈ N, y * z * y⁻¹ ∈ N := by
        intro y hy z hz
        have := hNn.conj_mem ⟨z, hNY hz⟩ (by rw [Subgroup.mem_subgroupOf]; exact hz) ⟨y, hy⟩
        rw [Subgroup.mem_subgroupOf] at this
        simpa using this
      have hodd := odd_orderOf_of_nilpotent_normal hNY hn' hO2 x hx
      obtain ⟨k, hk⟩ := h2 x (hNY hx)
      exact hmem hk hodd
    · rintro K ⟨hKY, -, hKq⟩ k hk
      have hperf : Group.IsPerfect ↥K := ⟨hKq.1⟩
      have h1 : K ≤ oTwoUpper Y := perfect_le_oTwoUpper' hKY hperf
      exact (oTwoUpper_le_of_pow_mem h2) (h1 hk)
  · rcases hL with hq | hnil
    · refine le_sup_of_le_right (le_sSup ⟨hLY, ?_, hq⟩)
      exact IsSubnormal.step hLY hnormal (IsSubnormal.refl _)
    · exact le_sup_of_le_left (le_sSup ⟨hLY, hnormal, hnil⟩)

end FStar

end CFSG.Quasithin.C124
