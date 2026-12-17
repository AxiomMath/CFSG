module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.ComponentInitial

variable {P Q : Type*} [Group P] [Group Q] {η : P →* Q}

theorem coprime_two_three : Nat.Coprime 2 3 := by norm_num

theorem exists_lift_pow_three_eq_one (hK : η.ker ≤ Subgroup.center P) (hK2 : IsPGroup 2 η.ker)
    {y : P} (hy : η y ^ 3 = 1) : ∃ x, η x = η y ∧ x ^ 3 = 1 := by
  have hy3 : y ^ 3 ∈ η.ker := by rw [MonoidHom.mem_ker, map_pow, hy]
  set k : η.ker := (hK2.powEquiv coprime_two_three).symm ⟨y ^ 3, hy3⟩⁻¹ with hk
  have hk3 : (k : P) ^ 3 = (y ^ 3)⁻¹ := by
    have h := (hK2.powEquiv coprime_two_three).apply_symm_apply ⟨y ^ 3, hy3⟩⁻¹
    rw [IsPGroup.powEquiv_apply, ← hk] at h
    exact congrArg Subtype.val h
  have hkc : Commute y k := Subgroup.mem_center_iff.mp (hK k.2) y
  refine ⟨y * k, ?_, ?_⟩
  · rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one]
  · rw [hkc.mul_pow, hk3, mul_inv_cancel]

theorem eq_of_pow_three_eq_one_of_map_eq (hK : η.ker ≤ Subgroup.center P)
    (hK2 : IsPGroup 2 η.ker) {x x' : P} (hx : x ^ 3 = 1) (hx' : x' ^ 3 = 1) (h : η x = η x') :
    x = x' := by
  have hk : x⁻¹ * x' ∈ η.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hkc : Commute x (x⁻¹ * x') := Subgroup.mem_center_iff.mp (hK hk) x
  have hk3 : (x⁻¹ * x') ^ 3 = 1 := by
    have h' : x' = x * (x⁻¹ * x') := by rw [mul_inv_cancel_left]
    rw [h', hkc.mul_pow, hx, one_mul] at hx'
    exact hx'
  have h1 : (⟨x⁻¹ * x', hk⟩ : η.ker) = 1 :=
    eq_one_of_pow_three_of_isPGroup hK2 (Subtype.ext (by simpa using hk3))
  have h2 : x⁻¹ * x' = 1 := congrArg Subtype.val h1
  exact (inv_mul_eq_one.mp h2)

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.GH74.GLS.Bg.Iii2
open Subgroup
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem exists_involution_normal {S P : Subgroup G} (hS : IsPGroup 2 ↥S) (hPS : P ≤ S)
    (hP : ∀ s ∈ S, ∀ p ∈ P, s * p * s⁻¹ ∈ P) (hne : P ≠ ⊥) :
    ∃ y ∈ P, orderOf y = 2 ∧ ∀ s ∈ S, s * y = y * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥S := hS.isNilpotent
  have hnorm : (P.subgroupOf S).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hPS]
    intro s hs
    rw [Subgroup.mem_normalizer_iff]
    intro p
    refine ⟨fun hp => hP s hs p hp, fun hp => ?_⟩
    have h := hP s⁻¹ (S.inv_mem hs) _ hp
    simpa [mul_assoc] using h
  have hne' : P.subgroupOf S ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro p hp
    have h1 : (⟨p, hPS hp⟩ : ↥S) ∈ P.subgroupOf S := hp
    rw [h, Subgroup.mem_bot] at h1
    exact Subgroup.mem_bot.2 (congrArg Subtype.val h1)
  have hZ := Group.IsNilpotent.inf_center_ne_bot_of_normal hne'
  have hA2 : IsPGroup 2 ↥((P.subgroupOf S ⊓ center ↥S).map S.subtype) :=
    hS.to_le (Subgroup.map_subtype_le _)
  have hAne : (P.subgroupOf S ⊓ center ↥S).map S.subtype ≠ ⊥ := by
    intro h
    apply hZ
    rw [eq_bot_iff]
    intro g hg
    have h1 : (g : G) ∈ (P.subgroupOf S ⊓ center ↥S).map S.subtype := ⟨g, hg, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    exact Subgroup.mem_bot.2 (Subtype.ext h1)
  obtain ⟨y, hyA, hy2⟩ := CFSG.exists_orderOf_eq_two_of_isPGroup hA2 hAne
  obtain ⟨g, ⟨hgP, hgZ⟩, rfl⟩ := hyA
  refine ⟨(g : G), hgP, hy2, fun s hs => ?_⟩
  exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hgZ ⟨s, hs⟩)

end CFSG.GH74.GLS.Bg.Iii2
