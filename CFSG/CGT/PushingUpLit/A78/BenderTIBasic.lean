module

public import CFSG.Open.FusionDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.CGT.PushingUpLit.A78

open CFSG.Open Subgroup

section TwoElements

variable {X : Type*} [Group X]

theorem mem_sylow_of_mem_normalizer [Finite X] (S : Sylow 2 X) {x : X}
    (hx : x ∈ normalizer ((S : Subgroup X) : Set X)) (h2 : ∃ k : ℕ, x ^ 2 ^ k = 1) :
    x ∈ (S : Subgroup X) := by
  have hle : (S : Subgroup X) ≤ normalizer ((S : Subgroup X) : Set X) := le_normalizer
  have hrel : Odd ((S : Subgroup X).relIndex (normalizer ((S : Subgroup X) : Set X))) := by
    have hdvd := Subgroup.relIndex_dvd_index_of_le hle
    have hnd := S.not_dvd_index
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h => hnd (h.trans hdvd)
  have hmem := mem_of_two_pow_of_odd_index
    ((S : Subgroup X).subgroupOf (normalizer ((S : Subgroup X) : Set X))) hrel
    (x := ⟨x, hx⟩) (by
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, Subtype.ext (by simpa using hk)⟩)
  exact (Subgroup.mem_subgroupOf.mp hmem)

end TwoElements

section StronglyEmbedded

variable {X : Type*} [Group X] [Finite X]

theorem fusionStronglyEmbedded_normalizer_of_ti (S : Sylow 2 X)
    (hTI : fusionIsTI (S : Subgroup X)) (hS1 : (S : Subgroup X) ≠ ⊥)
    (hnn : ¬ (S : Subgroup X).Normal) :
    fusionStronglyEmbedded (normalizer ((S : Subgroup X) : Set X)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun htop => hnn (normalizer_eq_top_iff.mp htop), ?_, ?_⟩
  · have hdvd : Nat.card (S : Subgroup X) ∣ Nat.card (normalizer ((S : Subgroup X) : Set X)) :=
      Subgroup.card_dvd_of_le le_normalizer
    obtain ⟨n, hn⟩ := S.isPGroup.exists_card_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hS1 (Subgroup.card_eq_one.mp (by simpa using hn))
    rw [even_iff_two_dvd]
    refine dvd_trans ?_ hdvd
    rw [hn]
    exact dvd_pow_self 2 hn0
  · intro g hg
    by_contra hodd
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := ↥(normalizer ((S : Subgroup X) : Set X) ⊓
      (normalizer ((S : Subgroup X) : Set X)).map (MulAut.conj g⁻¹).toMonoidHom)) 2 hodd
    have ht2 : (t : X) ^ 2 = 1 := by
      have := pow_orderOf_eq_one t
      rw [ht] at this
      exact congrArg Subtype.val this
    have ht1 : (t : X) ≠ 1 := by
      intro h1
      have : t = 1 := Subtype.ext h1
      rw [this, orderOf_one] at ht
      omega
    have h2 : ∃ k : ℕ, (t : X) ^ 2 ^ k = 1 := ⟨1, by simpa using ht2⟩
    have htM := t.2.1
    have htS : (t : X) ∈ (S : Subgroup X) := mem_sylow_of_mem_normalizer S htM h2
    obtain ⟨u, huM, hu⟩ := t.2.2
    have hu' : g⁻¹ * u * g = (t : X) := by simpa [MulAut.conj_apply] using hu
    have hug : u = g * (t : X) * g⁻¹ := by rw [← hu']; group
    have hu2 : ∃ k : ℕ, u ^ 2 ^ k = 1 := ⟨1, by
      rw [hug]
      have : (g * (t : X) * g⁻¹) ^ 2 = g * (t : X) ^ 2 * g⁻¹ := by
        rw [pow_two, pow_two]; group
      rw [pow_one, this, ht2]; group⟩
    have huS : u ∈ (S : Subgroup X) := mem_sylow_of_mem_normalizer S huM hu2
    have htSg : (t : X) ∈ (S : Subgroup X).map (MulAut.conj g⁻¹).toMonoidHom :=
      ⟨u, huS, hu⟩
    by_cases hconj : (S : Subgroup X).map (MulAut.conj g⁻¹).toMonoidHom = (S : Subgroup X)
    · exact hg (by
        have := mem_normalizer_of_map_conj_eq' hconj
        simpa using inv_mem this)
    · have hbot := hTI g⁻¹ hconj
      have : (t : X) ∈ (S : Subgroup X) ⊓ (S : Subgroup X).map (MulAut.conj g⁻¹).toMonoidHom :=
        ⟨htS, htSg⟩
      rw [hbot] at this
      exact ht1 (Subgroup.mem_bot.mp this)

end StronglyEmbedded

end CFSG.CGT.PushingUpLit.A78
