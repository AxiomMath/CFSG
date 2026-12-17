module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.CSide.DictFix
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.CSide.ModelDefs
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Shared.Mathlib.GroupTheory.Abelianization.Defs
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace CFSG.EvenSporadicStandard.HNRecog.CSide

open Subgroup QuadraticMap CFSG.RankThree.Literature.FSmith CFSG.EvenSporadicStandard.HNRecog
open scoped commutatorElement

variable {C : Type} [Group C] {Q : Subgroup C} [hQn : Q.Normal]
  [Module (ZMod 2) (Additive (Group.Abelianization Q))]

omit hQn [Module (ZMod 2) (Additive (Group.Abelianization Q))] in
theorem cSide_card_centerOf [Finite Q] (hE : IsExtraspecialPGroup 2 Q) :
    Nat.card ↥(centerOf Q) = 2 := by
  rw [dictFix_centerOf_eq_map_center, Subgroup.card_map_of_injective Q.subtype_injective,
    hE.2.2.2]

theorem cSide_mem_R_iff [Finite Q] (hE : IsExtraspecialPGroup 2 Q) {ρ : C}
    (hρ : Odd (orderOf ρ)) (x : ↥Q) :
    ((x : C) ∈ Q ⊓ Subgroup.centralizer ({ρ} : Set C) ↔
      conjLinEquiv hQn ρ (Additive.ofMul (Group.Abelianization.of x)) =
        Additive.ofMul (Group.Abelianization.of x)) := by
  rw [Subgroup.mem_inf, iff_true_intro x.2, true_and]
  have hiff : conjLinEquiv hQn ρ (Additive.ofMul (Group.Abelianization.of x)) =
      Additive.ofMul (Group.Abelianization.of x) ↔ ⁅ρ, (x : C)⁆ ∈ centerOf Q :=
    extraspecialConjOrth_apply_eq_iff hE ρ x
  have hcommiff : ⁅ρ, (x : C)⁆ ∈ centerOf Q ↔
      (x : C) ∈ Subgroup.centralizer ({ρ} : Set C) := by
    rw [← Subgroup.inv_mem_iff,
      show ⁅ρ, (x : C)⁆⁻¹ = ⁅(x : C), ρ⁆ from
        commutatorElement_inv (g₁ := ρ) (g₂ := (x : C))]
    exact cSide_comm_mem_centerOf_iff_of_odd hE hρ x.2
  rw [hiff, hcommiff]

theorem cSide_mem_centerOf_of_mem_center [Finite Q] (hE : IsExtraspecialPGroup 2 Q) {ρ : C}
    (hρ : Odd (orderOf ρ))
    (hnd : cSideFixedNondeg (extraspecialQuadForm hE) (conjLinEquiv hQn ρ)) {x : C}
    (hxR : x ∈ Q ⊓ Subgroup.centralizer ({ρ} : Set C))
    (hxcen : ∀ y ∈ Q ⊓ Subgroup.centralizer ({ρ} : Set C), x * y = y * x) :
    x ∈ centerOf Q := by
  have hxQ : x ∈ Q := (Subgroup.mem_inf.mp hxR).1
  have hxfix : conjLinEquiv hQn ρ (Additive.ofMul (Group.Abelianization.of (⟨x, hxQ⟩ : ↥Q))) =
      Additive.ofMul (Group.Abelianization.of (⟨x, hxQ⟩ : ↥Q)) := by
    have hconj : conjAut hQn ρ (⟨x, hxQ⟩ : ↥Q) = ⟨x, hxQ⟩ := by
      apply Subtype.ext
      rw [conjAut_apply]
      have hcomm : x * ρ = ρ * x :=
        Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hxR).2
      calc ρ * x * ρ⁻¹ = (x * ρ) * ρ⁻¹ := by rw [hcomm]
        _ = x := by group
    rw [conjLinEquiv_apply, hconj]
  apply (mem_centerOf_iff ⟨x, hxQ⟩).mpr
  apply (ofMul_of_eq_zero_iff hE ⟨x, hxQ⟩).mp
  by_contra hne
  obtain ⟨w, hwfix, hwne⟩ := hnd _ hxfix hne
  obtain ⟨y, rfl⟩ := exists_ofMul_of w
  have hyR : (y : C) ∈ Q ⊓ Subgroup.centralizer ({ρ} : Set C) :=
    (cSide_mem_R_iff hE hρ y).mpr hwfix
  have horth : polar (extraspecialQuadForm hE)
      (Additive.ofMul (Group.Abelianization.of (⟨x, hxQ⟩ : ↥Q)))
      (Additive.ofMul (Group.Abelianization.of y)) = 0 := by
    have hcommxy : (⟨x, hxQ⟩ : ↥Q) * y = y * ⟨x, hxQ⟩ :=
      Subtype.ext (hxcen (y : C) hyR)
    exact (polar_extraspecialQuadForm_eq_zero_iff hE (⟨x, hxQ⟩ : ↥Q) y).mpr hcommxy
  exact hwne horth

noncomputable def cSide_ofMulHom (Q : Subgroup C) :
    ↥Q →* Multiplicative (Additive (Group.Abelianization Q)) :=
  MonoidHom.mk' (fun q => Additive.ofMul (Group.Abelianization.of q)) (fun x y => by
    change Additive.ofMul (Group.Abelianization.of (x * y)) =
      Additive.ofMul (Group.Abelianization.of x) + Additive.ofMul (Group.Abelianization.of y)
    rw [ofMul_of_mul])

theorem cSide_mul_self_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : Multiplicative V) : v * v = 1 := by
  have h : Multiplicative.toAdd v + Multiplicative.toAdd v = 0 := by
    have h2 : (2 : ZMod 2) • Multiplicative.toAdd v = 0 := by
      rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
    simpa [show (2 : ZMod 2) = (1 : ZMod 2) + 1 from by decide, add_smul, one_smul] using h2
  apply Multiplicative.toAdd.injective
  simpa using h

theorem cSide_card_closure_pair {α : Type*} [CommGroup α] {a b : α}
    (ha : a * a = 1) (hb : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    Nat.card (Subgroup.closure ({a, b} : Set α)) = 4 := by
  have hab1 : a * b ≠ 1 := by
    intro h
    apply hab
    calc a = a * 1 := by rw [mul_one]
      _ = a * (b * b) := by rw [hb]
      _ = (a * b) * b := by group
      _ = 1 * b := by rw [h]
      _ = b := by rw [one_mul]
  have hset : (Subgroup.closure ({a, b} : Set α) : Set α) = {1, a, b, a * b} := by
    ext z
    change z ∈ Subgroup.closure ({a, b} : Set α) ↔ z ∈ ({1, a, b, a * b} : Set α)
    rw [Subgroup.mem_closure_pair]
    constructor
    · rintro ⟨m, n, rfl⟩
      rcases ComponentClassification.HarrisLit.Hin.zpow_eq_one_or_eq ha m with h | h <;>
        rcases ComponentClassification.HarrisLit.Hin.zpow_eq_one_or_eq hb n with h' | h' <;> rw [h, h'] <;> simp
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by simp⟩
  change Nat.card (Subgroup.closure ({a, b} : Set α) : Set α) = 4
  rw [Nat.card_coe_set_eq, hset]
  exact Set.ncard_eq_four.mpr ⟨1, a, b, a * b, Ne.symm ha1, Ne.symm hb1, Ne.symm hab1, hab,
    (fun h => hb1 (by
      have h1 : a * 1 = a * b := by rw [mul_one]; exact h
      exact (mul_left_cancel h1).symm)),
    (fun h => ha1 (by
      have h1 : b * 1 = b * a := by
        rw [mul_one]
        nth_rewrite 1 [h]
        rw [mul_comm]
      exact (mul_left_cancel h1).symm)),
    rfl⟩

theorem cSide_top_eq_closure {E : Subgroup C} {x y z : C} (hx : x ∈ E) (hy : y ∈ E)
    (hz : z ∈ E) (hE : E = Subgroup.closure ({x, y, z} : Set C)) :
    (⊤ : Subgroup ↥E) = Subgroup.closure ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set ↥E) := by
  apply Subgroup.map_injective E.subtype_injective
  rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
  conv_lhs => rw [hE]
  congr 1
  ext t
  simp

theorem cSide_exists_two_ne_one {α : Type*} [Group α] (h : 3 ≤ Nat.card α) :
    ∃ v w : α, v ≠ 1 ∧ w ≠ 1 ∧ v ≠ w := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have h1 : 1 < Nat.card α := by omega
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨v, hv⟩ : ∃ v : α, v ≠ 1 := exists_ne 1
  by_contra hcon
  have hkey : ∀ x : α, x = 1 ∨ x = v := by
    intro x
    by_cases hx : x = 1
    · exact Or.inl hx
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · exact absurd ⟨x, v, hx, hv, hxv⟩ hcon
  have hsub : (Set.univ : Set α) ⊆ ({1, v} : Set α) := fun x _ => hkey x
  have h2 : Nat.card α ≤ 2 := by
    have hle := Set.ncard_le_ncard hsub
    rwa [Set.ncard_univ, Set.ncard_pair (Ne.symm hv)] at hle
  omega

omit hQn [Module (ZMod 2) (Additive (Group.Abelianization ↥Q))] in
theorem cSide_center_eq_one_or {z : ↥Q} (hz : z ∈ Subgroup.center ↥Q) (_hz1 : z ≠ 1)
    (hzuniq : ∀ y : Subgroup.center ↥Q, y ≠ 1 → y = ⟨z, hz⟩)
    {a : ↥Q} (ha : a ∈ Subgroup.center ↥Q) : a = 1 ∨ a = z := by
  by_cases h : (⟨a, ha⟩ : Subgroup.center ↥Q) = 1
  · left; exact congrArg Subtype.val h
  · right; exact congrArg Subtype.val (hzuniq ⟨a, ha⟩ h)

end CFSG.EvenSporadicStandard.HNRecog.CSide
