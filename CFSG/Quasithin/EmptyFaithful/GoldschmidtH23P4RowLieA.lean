module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtH23P4Core
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin.H23P4

open CFSG.QuasithinUnique

theorem NoFiveIndex.of_sylow {Γ : Type*} [Group Γ] [Finite Γ] {S₁ : Subgroup Γ}
    (hS₁ : IsSylowTwoOf S₁ ⊤)
    (h : ∀ U : Subgroup Γ, S₁ ≤ U → ∀ b : ℕ, S₁.relIndex U = 5 ^ b → b = 0) : NoFiveIndex Γ := by
  intro S₀ U hS₀ hle b hb
  obtain ⟨g, hg⟩ := QP.exists_conj_isSylowTwoOf hS₀ hS₁
  refine h (U.map (MulAut.conj g).toMonoidHom) ?_ b ?_
  · rw [hg]
    exact Subgroup.map_mono hle
  · rw [hg, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
    exact hb

theorem lt_five_of_five_pow_le {b : ℕ} (h : 5 ^ b ≤ 2520) : b < 5 := by
  by_contra hb
  have := Nat.pow_le_pow_right (by norm_num : 0 < 5) (not_lt.mp hb)
  norm_num at this
  omega

theorem NoFiveIndex.of_card_overgroups {Γ : Type*} [Group Γ] [Finite Γ] {S₁ : Subgroup Γ}
    (hS₁ : IsSylowTwoOf S₁ ⊤) {s : ℕ} (hs : Nat.card S₁ = s) (hs0 : 0 < s) (L : List ℕ)
    (hL : ∀ U : Subgroup Γ, S₁ ≤ U → Nat.card U ∈ L) (hle : ∀ x ∈ L, x ≤ 2520)
    (hcheck : ∀ c < 5, 0 < c → 5 ^ c * s ∉ L) : NoFiveIndex Γ := by
  refine NoFiveIndex.of_sylow hS₁ fun U hU b hb => ?_
  by_contra h0
  have hcard : Nat.card U = 5 ^ b * s := by rw [card_eq_relIndex_mul_card hU, hb, hs]
  have hmem := hL U hU
  have h1 := hle _ hmem
  rw [hcard] at h1 hmem
  have hb5 : b < 5 := lt_five_of_five_pow_le (le_trans (Nat.le_mul_of_pos_right _ hs0) h1)
  exact hcheck b hb5 (Nat.pos_of_ne_zero h0) hmem

end CFSG.Quasithin.H23P4
