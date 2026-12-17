module

public import CFSG.Open.Defs

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Open

open scoped commutatorElement

theorem commutator_mem_of_sup_eq_top {G : Type*} [Group G] {M T : Subgroup G} [M.Normal]
    (hMT : M ⊔ T = ⊤) (hT : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (x y : G) : ⁅x, y⁆ ∈ M := by
  have hdec : ∀ g : G, ∃ t ∈ T, g * t⁻¹ ∈ M := by
    intro g
    have hg : g ∈ M ⊔ T := by rw [hMT]; exact Subgroup.mem_top g
    obtain ⟨m, hm, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    exact ⟨t, ht, by simpa using hm⟩
  obtain ⟨s, hs, hxs⟩ := hdec x
  obtain ⟨t, ht, hyt⟩ := hdec y
  have hmk : ∀ {g h : G}, g * h⁻¹ ∈ M → (QuotientGroup.mk' M) g = (QuotientGroup.mk' M) h := by
    intro g h hgh
    have h1 : (QuotientGroup.mk' M) (g * h⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hgh
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  have hst : s * t = t * s := hT s hs t ht
  rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, map_commutatorElement, hmk hxs, hmk hyt,
    ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2 hst, map_one]

theorem pow_mem_of_mem_sup {G : Type*} [Group G] [Finite G] {K W : Subgroup G}
    (hWK : W ≤ Subgroup.normalizer (K : Set G)) {x : G} (hx : x ∈ K ⊔ W) :
    x ^ Nat.card W ∈ K := by
  set Nn := Subgroup.normalizer (K : Set G) with hNn
  have hKN : K ≤ Nn := Subgroup.le_normalizer
  have hKWN : K ⊔ W ≤ Nn := sup_le hKN hWK
  have hn : (K.subgroupOf Nn).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).2 le_rfl
  have hx' : (⟨x, hKWN hx⟩ : ↥Nn) ∈ K.subgroupOf Nn ⊔ W.subgroupOf Nn := by
    rw [← Subgroup.subgroupOf_sup hKN hWK]
    exact (Subgroup.mem_subgroupOf).2 hx
  obtain ⟨k, hk, w, hw, hkw⟩ := Subgroup.mem_sup_of_normal_left.1 hx'
  have hwn : w ^ Nat.card W = 1 := by
    have hc : Nat.card (W.subgroupOf Nn) = Nat.card W :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWK).toEquiv
    have := pow_card_eq_one' (G := ↥(W.subgroupOf Nn)) (x := ⟨w, hw⟩)
    rw [hc] at this
    exact congrArg Subtype.val this
  have hmk : (QuotientGroup.mk' (K.subgroupOf Nn)) k = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hk
  have h1 : (QuotientGroup.mk' (K.subgroupOf Nn)) ((⟨x, hKWN hx⟩ : ↥Nn) ^ Nat.card W) = 1 := by
    rw [← hkw, map_pow, map_mul, hmk, one_mul, ← map_pow, hwn, map_one]
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
  exact (Subgroup.mem_subgroupOf).1 h1

end CFSG.HardMathSupport.Dickson.I271
