module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG

theorem eq_bot_or_eq_top_of_normal {G : Type*} [Group G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H.Normal) : H = ⊥ ∨ H = ⊤ := by
  let := hH
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H

theorem subring_isMulCommutative_closure {R : Type*} [Ring R] {s : Set R}
    (hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) : IsMulCommutative (Subring.closure s) :=
  Subring.isMulCommutative_closure (fun a ha b hb _ => hcomm a ha b hb)

theorem card_dvd_of_surjective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) : Nat.card H ∣ Nat.card G :=
  Subgroup.card_dvd_of_surjective hf

end CFSG

end

namespace CFSG.LargeEvenClassification.Helpers
universe groupUniverse targetUniverse

public theorem subgroup_map_forward_inverse_mulEquiv {Ambient : Type groupUniverse} [Group Ambient]
    {Target : Type targetUniverse} [Group Target] (coordinates : Ambient ≃* Target)
    (SubgroupOfTarget : Subgroup Target) :
    (SubgroupOfTarget.map coordinates.symm.toMonoidHom).map coordinates.toMonoidHom =
      SubgroupOfTarget := by
  have hcomposition : coordinates.toMonoidHom.comp coordinates.symm.toMonoidHom =
      MonoidHom.id Target := by
    ext element
    exact coordinates.apply_symm_apply element
  rw [Subgroup.map_map, hcomposition, Subgroup.map_id]

end CFSG.LargeEvenClassification.Helpers

namespace CFSG.Quasithin.H13.P31Sz
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.thc_card_sup_dvd {A B : Subgroup G} (hB : B ≤ Subgroup.normalizer (A : Set G)) :
    Nat.card ↥(A ⊔ B) ∣ Nat.card ↥A * Nat.card ↥B := by
  set X : Subgroup G := A ⊔ B with hX
  have hAX : A ≤ X := le_sup_left
  have hBX : B ≤ X := le_sup_right
  have hXN : X ≤ Subgroup.normalizer (A : Set G) :=
    sup_le Subgroup.le_normalizer hB
  have hAn : (A.subgroupOf X).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAX).2 hXN
  have h1 : (A.subgroupOf X) ⊔ (B.subgroupOf X) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hAX hBX]
    exact Subgroup.subgroupOf_self _
  have h2 : (A.subgroupOf X).relIndex (B.subgroupOf X ⊔ A.subgroupOf X) =
      (A.subgroupOf X).relIndex (B.subgroupOf X) := Subgroup.relIndex_sup_right _ _
  rw [sup_comm, h1, Subgroup.relIndex_top_right] at h2
  have h3 : (A.subgroupOf X).index ∣ Nat.card ↥(B.subgroupOf X) := by
    rw [h2]
    exact Subgroup.relIndex_dvd_card _ _
  have h4 : Nat.card ↥(A.subgroupOf X) * (A.subgroupOf X).index = Nat.card ↥X :=
    Subgroup.card_mul_index _
  have hA : Nat.card ↥(A.subgroupOf X) = Nat.card ↥A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAX).toEquiv
  have hB' : Nat.card ↥(B.subgroupOf X) = Nat.card ↥B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBX).toEquiv
  rw [hB'] at h3
  rw [← h4, hA]
  exact Nat.mul_dvd_mul_left _ h3

end CFSG.Quasithin.H13.P31Sz

namespace CFSG.GH74.GLS.Stage2.Signalizer.L48
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.StandardType.mem_normalizer_map_aux {G H : Type*} [Group G] [Group H] (f : G →* H) {K : Subgroup G} {x : G}
    (hx : x ∈ normalizer (K : Set G)) : f x ∈ normalizer ((K.map f : Subgroup H) : Set H) := by
  have fwd : ∀ x : G, x ∈ normalizer (K : Set G) → ∀ y ∈ K.map f, f x * y * (f x)⁻¹ ∈ K.map f := by
    intro x hx y hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨x * k * x⁻¹, (Subgroup.mem_normalizer_iff.mp hx k).mp hk, by simp⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fwd x hx y, fun hy => ?_⟩
  have := fwd x⁻¹ ((normalizer (K : Set G)).inv_mem hx) _ hy
  simpa [mul_assoc] using this

end CFSG.GH74.GLS.Stage2.Signalizer.L48

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.Lift55Aux
open Subgroup
open scoped Pointwise commutatorElement

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.Lift55Aux

namespace CFSG.ClassicalGroups.Orthogonal.UnitaryOmega
variable {F : Type} [Field F]

public theorem _root_.CFSG.stab9_exists_mu (hq : 4 ≤ Nat.card F) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun b : Bool => if b then (1 : F) else 0) := by
    intro c
    by_cases hc : c = 0
    · exact ⟨false, by simp [hc]⟩
    · have hc1 : c = 1 := h c hc
      exact ⟨true, by simp [hc1]⟩
  have hle : Nat.card F ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
  have h2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

end CFSG.ClassicalGroups.Orthogonal.UnitaryOmega

namespace CFSG.RankThree.PartTwo.Sec6
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem three_subgroups_mod {X Y Z N : Subgroup G}
    (hX : X ≤ Subgroup.normalizer (N : Set G)) (hY : Y ≤ Subgroup.normalizer (N : Set G))
    (hZ : Z ≤ Subgroup.normalizer (N : Set G)) (h1 : ⁅⁅X, Y⁆, Z⁆ ≤ N) (h2 : ⁅⁅Y, Z⁆, X⁆ ≤ N) :
    ⁅⁅Z, X⁆, Y⁆ ≤ N := by
  set M := Subgroup.normalizer (N : Set G)
  have hN : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer Subgroup.le_normalizer).mpr le_rfl
  set π := QuotientGroup.mk' (N.subgroupOf M)
  have hmap : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      ⁅⁅A, B⁆, C⁆ = (⁅⁅A.subgroupOf M, B.subgroupOf M⁆, C.subgroupOf M⁆).map M.subtype := by
    intro A B C hA hB hC
    rw [Subgroup.map_commutator, Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
      Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hC]
  have key : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      (⁅⁅A, B⁆, C⁆ ≤ N ↔ ⁅⁅(A.subgroupOf M).map π, (B.subgroupOf M).map π⁆,
        (C.subgroupOf M).map π⁆ = ⊥) := by
    intro A B C hA hB hC
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk', hmap A B C hA hB hC]
    constructor
    · intro h x hx
      exact Subgroup.mem_subgroupOf.mpr (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (h hx)
  rw [key X Y Z hX hY hZ] at h1
  rw [key Y Z X hY hZ hX] at h2
  rw [key Z X Y hZ hX hY]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.commutator_eq_self_of_simple {F : Subgroup Γ} [IsSimpleGroup F]
    (hnc : ¬ IsMulCommutative F) : ⁅F, F⁆ = F := by
  have h1 : _root_.commutator F = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator F) with h | h
    · exact absurd ((commutator_eq_bot_iff F).mp h) hnc
    · exact h
  rw [← Subgroup.map_subtype_commutator, h1, Subgroup.map_top, Subgroup.range_subtype]

end CFSG

namespace CFSG.GH74.GLS.TwoThin
open Subgroup
open scoped commutatorElement

public theorem commutator_eq_top_of_simple {G : Type} [Group G] (hs : IsSimpleGroup G)
    (hn : ∃ a b : G, a * b ≠ b * a) : commutator G = ⊤ := by
  rcases (inferInstance : (commutator G).Normal).eq_bot_or_eq_top with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hn
    apply hab
    have hmem : ⁅a, b⁆ ∈ commutator G := Subgroup.commutator_mem_commutator (mem_top a) (mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  · exact h

end CFSG.GH74.GLS.TwoThin

namespace CFSG.Wreathed.ConditionalFirstFourierRows

public theorem exists_third : ∀ e f : Fin 3, ∃ g : Fin 3, g ≠ e ∧ g ≠ f := by decide

end CFSG.Wreathed.ConditionalFirstFourierRows

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie
variable {K : Type} [Field K]

public theorem zpow_pow_comm' (a : Kˣ) (k : ℤ) (n : ℕ) : (a ^ k) ^ n = (a ^ n) ^ k := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.Quasithin.S153EH60
variable {H : Type*} {B : Type*} [Group H] [Group B]

public theorem card_map_mul_card_inf_ker [Finite H] (φ : H →* B) (C : Subgroup H) :
    Nat.card (C.map φ) * Nat.card ↥(φ.ker ⊓ C) = Nat.card C := by
  rw [← Subgroup.relIndex_ker, Subgroup.relIndex_mul_card]

end CFSG.Quasithin.S153EH60

namespace CFSG.Quasithin.CommMod
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_of_pow_mem {N : Subgroup G} {x : G} {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : x ^ a ∈ N) (hb : x ^ b = 1) : x ∈ N := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have e : x = (x ^ a) ^ (Nat.gcdA a b) * (x ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [e, hb, one_zpow, mul_one]
  exact N.zpow_mem ha _

end CFSG.Quasithin.CommMod
