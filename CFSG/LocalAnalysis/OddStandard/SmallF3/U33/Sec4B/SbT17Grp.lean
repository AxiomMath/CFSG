module

public import Mathlib.GroupTheory.Sylow

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B

open Subgroup

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem isPGroup_two_of_normal {K N : Subgroup G} {n : ℕ} (hK : Nat.card K = 3 * 2 ^ n)
    (hNK : N ≤ K) (hN : ∀ k ∈ K, ∀ x ∈ N, k * x * k⁻¹ ∈ N) {ρ : G} (hρK : ρ ∈ K)
    (hρ3 : ρ ^ 3 = 1) (_hρ1 : ρ ≠ 1) (hρN : ρ ∉ N) : IsPGroup 2 N := by
  have hN'norm : (N.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff hNK).mpr (fun h k hh hk => hN k hk h hh)
  let ρ' : K := ⟨ρ, hρK⟩
  have hρ'3 : ρ' ^ 3 = 1 := Subtype.ext (by simpa using hρ3)
  have hρ'N : ρ' ∉ N.subgroupOf K := fun h => hρN (Subgroup.mem_subgroupOf.mp h)
  have hq3 : (QuotientGroup.mk' (N.subgroupOf K) ρ') ^ 3 = 1 := by
    rw [← map_pow, hρ'3, map_one]
  have hq1 : QuotientGroup.mk' (N.subgroupOf K) ρ' ≠ 1 := by
    intro h
    exact hρ'N ((QuotientGroup.eq_one_iff ρ').mp h)
  have horder : orderOf (QuotientGroup.mk' (N.subgroupOf K) ρ') = 3 :=
    orderOf_eq_prime hq3 hq1
  have h3dvd : 3 ∣ (N.subgroupOf K).index := by
    rw [Subgroup.index_eq_card]
    exact horder ▸ orderOf_dvd_natCard _
  obtain ⟨m, hm⟩ := h3dvd
  have hcardN' : Nat.card (N.subgroupOf K) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK)
  have hmul : (N.subgroupOf K).index * Nat.card (N.subgroupOf K) = Nat.card ↥K :=
    Subgroup.index_mul_card _
  rw [hm, hcardN', hK] at hmul
  have hmul' : m * Nat.card N = 2 ^ n := by
    have hh : 3 * (m * Nat.card N) = 3 * 2 ^ n := by
      simpa [mul_assoc] using hmul
    exact Nat.mul_left_cancel (by norm_num) hh
  exact IsPGroup.of_card_dvd_pow (p := 2) (n := n)
    ⟨m, by rw [mul_comm]; exact hmul'.symm⟩

omit [Finite G] in
theorem le_of_normal_isPGroup {K N 𝒮 : Subgroup G} (hNK : N ≤ K)
    (hN : ∀ k ∈ K, ∀ x ∈ N, k * x * k⁻¹ ∈ N) (hN2 : IsPGroup 2 N) (_h𝒮K : 𝒮 ≤ K)
    (h𝒮 : IsPGroup 2 𝒮) (hidx : ¬ 2 ∣ 𝒮.relIndex K) : N ≤ 𝒮 := by
  have hN'norm : (N.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff hNK).mpr (fun h k hh hk => hN k hk h hh)
  have hN2' : IsPGroup 2 (N.subgroupOf K) := hN2.comap_subtype
  have h𝒮2' : IsPGroup 2 (𝒮.subgroupOf K) := h𝒮.comap_subtype
  have hidx' : ¬ 2 ∣ (𝒮.subgroupOf K).index := hidx
  have hle' : N.subgroupOf K ≤ 𝒮.subgroupOf K := by
    simpa using hN2'.le_sylow_of_normal (h𝒮2'.toSylow hidx')
  intro x hx
  have hx' : (⟨x, hNK hx⟩ : K) ∈ N.subgroupOf K := Subgroup.mem_subgroupOf.mpr hx
  have hS : (↑(⟨x, hNK hx⟩ : K) : G) ∈ 𝒮 := Subgroup.mem_subgroupOf.mp (hle' hx')
  simpa using hS

end CFSG.OddStandard.SmallF3.HarrisU33.S4B
