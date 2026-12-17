module

public import CFSG.GroupTheory.ABGLocalTools.CoreLemmas
public import CFSG.CGT.PushingUpLit.LIT.Foote.TightAux
import CFSG.GroupTheory.ElemAbelianClosure

public section

namespace CFSG.CGT.PushingUpLit.LIT.Foote.L54

open CFSG CFSG.ABGLocalTools CFSG.ComponentClassification.AschbacherTightEmbedding

variable {G : Type} [Group G] [Finite G]

theorem exists_conj_mem_sylow {X Q : Subgroup G} (hQ : IsSylowOf 2 Q X) {a : G} (haX : a ∈ X)
    (ha2 : ∃ n : ℕ, a ^ 2 ^ n = 1) : ∃ x ∈ X, x * a * x⁻¹ ∈ Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, haS⟩ := GH74.GLS.C3.Layer1.Bk.exists_isSylowOf_ge_two (isPGroup_zpowers ha2)
    (Subgroup.zpowers_le.2 haX)
  obtain ⟨k, hk, hconj⟩ := hQ.exists_mem_conj hS
  refine ⟨k⁻¹, X.inv_mem hk, ?_⟩
  have := (hconj a).1 (haS (Subgroup.mem_zpowers a))
  simpa using this

theorem exists_involution_of_even {K : Subgroup G} (hK : Even (Nat.card K)) :
    ∃ u ∈ K, u ≠ 1 ∧ u * u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := ↥K) 2 (even_iff_two_dvd.1 hK)
  refine ⟨(u : G), u.2, fun h => ?_, ?_⟩
  · have : u = 1 := Subtype.ext h
    rw [this, orderOf_one] at hu
    omega
  · have h2 : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
    have := congrArg Subtype.val h2
    simpa [pow_two] using this

theorem exists_inf_ne_bot_of_even {T P : Subgroup G} (hT : IsSylowOf 2 T P) {x : G}
    (hx : Even (Nat.card ↥(P ⊓ rightConjugate P x))) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, T ⊓ rightConjugate T (p₂ * x * p₁) ≠ ⊥ := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_involution_of_even hx
  have huP : u ∈ P := (Subgroup.mem_inf.1 hu).1
  have huPx : x * u * x⁻¹ ∈ P := (mem_rightConjugate_iff _ _ _).1 (Subgroup.mem_inf.1 hu).2
  have hu2' : ∃ n : ℕ, u ^ 2 ^ n = 1 := ⟨1, by simpa [pow_two] using hu2⟩
  have hv2 : ∃ n : ℕ, (x * u * x⁻¹) ^ 2 ^ n = 1 :=
    ⟨1, by rw [pow_one, pow_two]; calc x * u * x⁻¹ * (x * u * x⁻¹) = x * (u * u) * x⁻¹ := by group
      _ = 1 := by rw [hu2]; group⟩
  obtain ⟨k, hk, hkT⟩ := exists_conj_mem_sylow hT huP hu2'
  obtain ⟨k₂, hk₂, hk₂T⟩ := exists_conj_mem_sylow hT huPx hv2
  refine ⟨k⁻¹, P.inv_mem hk, k₂, hk₂, fun hbot => ?_⟩
  have hmem : k * u * k⁻¹ ∈ T ⊓ rightConjugate T (k₂ * x * k⁻¹) := by
    refine Subgroup.mem_inf.2 ⟨hkT, ?_⟩
    rw [mem_rightConjugate_iff]
    have e : k₂ * x * k⁻¹ * (k * u * k⁻¹) * (k₂ * x * k⁻¹)⁻¹ = k₂ * (x * u * x⁻¹) * k₂⁻¹ := by
      group
    rw [e]
    exact hk₂T
  rw [hbot, Subgroup.mem_bot] at hmem
  apply hu1
  have : u = k⁻¹ * (k * u * k⁻¹) * k := by group
  rw [this, hmem]
  group

end CFSG.CGT.PushingUpLit.LIT.Foote.L54
