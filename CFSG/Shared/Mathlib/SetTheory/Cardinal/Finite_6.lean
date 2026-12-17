module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.SetTheory.Cardinal.Finite

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_normal_two_subgroup_perm_fin3_eq_bot {G : Type*} [Group G] [Finite G]
    (ψ : G →* Equiv.Perm (Fin 3)) (hψ : Function.Injective ψ)
    (hodd : ∃ u : G, orderOf u = 3) {T : Subgroup G} [T.Normal]
    (hT2 : ∀ x ∈ T, ∃ n : ℕ, x ^ 2 ^ n = 1) : T = ⊥ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hpg : IsPGroup 2 ↥T := fun x => by
    obtain ⟨n, hn⟩ := hT2 x.1 x.2
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  obtain ⟨k, hk⟩ := hpg.exists_card_eq
  have hdvd6 : Nat.card ↥T ∣ 6 := by
    have h1 : Nat.card (T.map ψ) ∣ Nat.card (Equiv.Perm (Fin 3)) :=
      Subgroup.card_subgroup_dvd_card (T.map ψ)
    rw [Subgroup.card_map_of_injective hψ, hcard6] at h1
    exact h1
  have hk_le : k ≤ 1 := by
    rw [hk] at hdvd6
    by_contra h
    have h2 : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    have h4 : (4 : ℕ) ∣ 6 := by
      have h1 : (4 : ℕ) ∣ 2 ^ k := by simpa using h2
      exact h1.trans hdvd6
    norm_num at h4
  have hcardT : Nat.card ↥T ∣ 2 := by
    rw [hk]
    exact pow_dvd_pow 2 hk_le
  have hcardTle : Nat.card ↥T ≤ 2 := Nat.le_of_dvd (by norm_num) hcardT
  rw [Subgroup.eq_bot_iff_forall]
  intro t ht
  by_contra ht1
  obtain ⟨u, hu⟩ := hodd
  have hu1 : u ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hu
    norm_num at hu
  have ht2 : t ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((Subgroup.orderOf_dvd_natCard T ht).trans hcardT)
  have hconj_mem : u * t * u⁻¹ ∈ T := (inferInstance : T.Normal).conj_mem t ht u
  have hcentral : u * t * u⁻¹ = t := by
    have ha : (⟨t, ht⟩ : ↥T) ≠ 1 := fun h1 => ht1 (Subtype.ext_iff.mp h1)
    have hb : (⟨u * t * u⁻¹, hconj_mem⟩ : ↥T) ≠ 1 := by
      intro h1
      apply ha
      have h1' : u * t * u⁻¹ = 1 := Subtype.ext_iff.mp h1
      refine Subtype.ext ?_
      calc t = u⁻¹ * (u * t * u⁻¹) * u := by group
        _ = u⁻¹ * 1 * u := by rw [h1']
        _ = 1 := by group
    exact (Subtype.ext_iff.mp
      (eq_of_ne_one_of_card_le_two hcardTle ha hb)).symm
  have hu3 : u ^ 3 = 1 := by simpa [hu] using pow_orderOf_eq_one u
  have hu2ne : u ^ 2 ≠ 1 := by
    intro h2
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [hu] at hdvd
    norm_num at hdvd
  have htu : t * u = u * t := by
    have h1 : u * t = t * u := by
      calc u * t = (u * t * u⁻¹) * u := by group
        _ = t * u := by rw [hcentral]
    exact h1.symm
  have hψt2 : (ψ t) ^ 2 = 1 := by
    calc (ψ t) ^ 2 = ψ (t ^ 2) := (map_pow ψ t 2).symm
      _ = ψ 1 := by rw [ht2]
      _ = 1 := map_one ψ
  have hψu3 : (ψ u) ^ 3 = 1 := by
    calc (ψ u) ^ 3 = ψ (u ^ 3) := (map_pow ψ u 3).symm
      _ = ψ 1 := by rw [hu3]
      _ = 1 := map_one ψ
  have htu3 : (t * u) ^ 3 = t := by
    rw [Commute.mul_pow htu 3]
    rw [show t ^ 3 = t by rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, ht2, one_mul],
      hu3, mul_one]
  have htu6 : (t * u) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, htu3, ht2]
  have hcomm_ψ : Commute (ψ t) (ψ u) := by
    show ψ t * ψ u = ψ u * ψ t
    rw [(map_mul ψ t u).symm, ← map_mul, htu]
  have hσ6 : (ψ t * ψ u) ^ 6 = 1 := by
    calc (ψ t * ψ u) ^ 6 = (ψ (t * u)) ^ 6 := by rw [map_mul]
      _ = ψ ((t * u) ^ 6) := (map_pow ψ (t * u) 6).symm
      _ = ψ 1 := by rw [htu6]
      _ = 1 := map_one ψ
  rcases s16h_perm_fin3_pow_six (ψ t * ψ u) hσ6 with h3 | h2
  · have h3' : (ψ t) ^ 3 = 1 := by
      have h := h3
      rw [hcomm_ψ.mul_pow 3] at h
      rw [hψu3, mul_one] at h
      exact h
    have hψt : ψ t = 1 := by
      calc ψ t = (ψ t) ^ 2 * ψ t := by rw [hψt2, one_mul]
        _ = (ψ t) ^ 3 := (pow_succ (ψ t) 2).symm
        _ = 1 := h3'
    exact ht1 (hψ (by rw [hψt, map_one]))
  · have h2' : (ψ u) ^ 2 = 1 := by
      have h := h2
      rw [hcomm_ψ.mul_pow 2] at h
      rw [hψt2, one_mul] at h
      exact h
    exact hu2ne (hψ (by rw [map_pow, h2', map_one]))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GH72.E4b
open Subgroup
variable {G : Type*} [Group G]

public theorem exists_mem_ne_one_ne {K : Subgroup G} (hK : IsKleinFour K) (x : G) :
    ∃ y ∈ K, y ≠ 1 ∧ y ≠ x := by
  by_cases hx : x ∈ K
  · obtain ⟨y, hy1, hyx⟩ := exists_ne_one_ne_of_card_four (@IsKleinFour.card_four _ _ hK)
      (⟨x, hx⟩ : K)
    exact ⟨y, y.2, fun h => hy1 (Subtype.ext h), fun h => hyx (Subtype.ext h)⟩
  · obtain ⟨y, hy1, -⟩ := exists_ne_one_ne_of_card_four (@IsKleinFour.card_four _ _ hK) 1
    exact ⟨y, y.2, fun h => hy1 (Subtype.ext h), fun h => hx (h ▸ y.2)⟩

end CFSG.GH72.E4b
