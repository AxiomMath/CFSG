module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Linarith.Frontend
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coset.Card`

Lemmas about notions from `Mathlib.GroupTheory.Coset.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_dvd_of_stabilizer_eq_bot {H S : Type*} [Group H] [MulAction H S] [Finite H]
    [Finite S] (h : ∀ s : S, MulAction.stabilizer H s = ⊥) : Nat.card H ∣ Nat.card S := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient H S) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer H S), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  rw [h]
  exact dvd_of_eq (Subgroup.index_bot (G := H)).symm

theorem card_map_eq_card_quotient_ker {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (Y : Subgroup G) : Nat.card (Y.map φ) = Nat.card (Y ⧸ (φ.comp Y.subtype).ker) := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (φ.comp Y.subtype)).toEquiv,
    MonoidHom.range_comp, Subgroup.range_subtype]

open scoped Pointwise in
theorem card_mul_set_mul_card_inf {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card ((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have hstab : MulAction.stabilizer A (QuotientGroup.mk (1 : G) : G ⧸ B) = B.subgroupOf A := by
    ext s
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    show QuotientGroup.mk ((s : G) * 1) = (QuotientGroup.mk (1 : G) : G ⧸ B) ↔ (s : G) ∈ B
    rw [QuotientGroup.eq]
    simp
  have horb : MulAction.orbit A (QuotientGroup.mk (1 : G) : G ⧸ B) =
      QuotientGroup.mk '' (A : Set G) := by
    ext y
    constructor
    · intro hy
      obtain ⟨s, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      refine ⟨(s : G), s.2, ?_⟩
      show QuotientGroup.mk (s : G) = QuotientGroup.mk ((s : G) * 1)
      rw [mul_one]
    · rintro ⟨g, hg, rfl⟩
      refine MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩, ?_⟩
      show QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
  have h2 : Nat.card ↑(QuotientGroup.mk '' (A : Set G) : Set (G ⧸ B)) = B.relIndex A := by
    rw [Nat.card_coe_set_eq, ← horb, ← MulAction.index_stabilizer, hstab]
    rfl
  have h3 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G)
  have h4 := Subgroup.relIndex_mul_card B A
  rw [inf_comm] at h4
  rw [h3, h2, mul_assoc, h4, mul_comm]

theorem card_quotient_le_of_le {Γ : Type*} [Group Γ] [Finite Γ] {K P : Subgroup Γ}
    (hKP : K ≤ P) : Nat.card (Γ ⧸ P) ≤ Nat.card (Γ ⧸ K) :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K)))
    (Subgroup.index_dvd_of_le hKP)

theorem card_section_lt {G : Type} [Group G] [Finite G] {K : Subgroup G} (hK : K ≠ ⊤)
    (L : Subgroup K) : Nat.card (K ⧸ L) < Nat.card G :=
  calc Nat.card (K ⧸ L)
      ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _)
    _ < Nat.card (⊤ : Subgroup G) := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.2 hK)
    _ = Nat.card G := Subgroup.card_top

section

open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem card_setMul_mul_card_inf (A B : Subgroup G) :
    Nat.card ((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G)
  have h2 : Nat.card (MulAction.orbit ↥A (((1 : G) : G ⧸ B))) *
      Nat.card (MulAction.stabilizer ↥A (((1 : G) : G ⧸ B))) = Nat.card ↥A := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup ↥A _)
  have hset : ((A : Set G).image (QuotientGroup.mk : G → G ⧸ B)) =
      MulAction.orbit ↥A (((1 : G) : G ⧸ B)) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, by simp [Subgroup.smul_def]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, by simp [Subgroup.smul_def]⟩
  have hstab : Nat.card ↥(MulAction.stabilizer ↥A (((1 : G) : G ⧸ B))) =
      Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr
      { toFun := fun a => ⟨(a.1 : G), a.1.2, ?_⟩
        invFun := fun x => ⟨⟨(x : G), (Subgroup.mem_inf.mp x.2).1⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · obtain ⟨a, ha⟩ := a
      have := MulAction.mem_stabilizer_iff.mp ha
      simpa [Subgroup.smul_def, QuotientGroup.eq] using this
    · rw [MulAction.mem_stabilizer_iff]
      simpa [Subgroup.smul_def, QuotientGroup.eq] using (Subgroup.mem_inf.mp x.2).2
  rw [h1, hset, ← h2, ← hstab]
  ac_rfl

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_coe_mul_eq {R Y : Subgroup G} (hRY : R ⊓ Y = ⊥) :
    Nat.card ((R : Set G) * (Y : Set G)) = Nat.card R * Nat.card Y := by
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, mul_comm]
  congr 1
  rw [Nat.card_image_of_injOn]
  · rfl
  · intro a ha b hb hab
    have h := QuotientGroup.eq.mp hab
    have hmem : a⁻¹ * b ∈ R ⊓ Y := ⟨R.mul_mem (R.inv_mem ha) hb, h⟩
    rw [hRY, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact hmem

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_quotient_lt {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have h2 : 2 ≤ Nat.card N := by
    have := (Subgroup.one_lt_card_iff_ne_bot N).mpr hN
    omega
  have h3 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  nlinarith

end

section

universe u

theorem card_quot_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card (G ⧸ H) ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card H)

open scoped Pointwise in
open Subgroup in
theorem uc22p22r_mul_eq_of_card {G : Type} [Group G] [Finite G]
    {A T Y : Subgroup G} (hAY : A ≤ Y) (hTY : T ≤ Y) (hAT : A ⊓ T = ⊥)
    (hcard : Nat.card A * Nat.card T = Nat.card Y) :
    (A : Set G) * (T : Set G) = (Y : Set G) := by
  have hsub : (A : Set G) * (T : Set G) ⊆ (Y : Set G) := by
    rintro _ ⟨a, ha, t, ht, rfl⟩
    exact Y.mul_mem (hAY ha) (hTY ht)
  have hinj : Set.InjOn (fun p : G × G => p.1 * p.2) ((A : Set G) ×ˢ (T : Set G)) := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩ ⟨a', t'⟩ ⟨ha', ht'⟩ h
    simp only at h
    have h1 : a'⁻¹ * a = t' * t⁻¹ := by
      calc a'⁻¹ * a = a'⁻¹ * (a * t) * t⁻¹ := by group
        _ = a'⁻¹ * (a' * t') * t⁻¹ := by rw [h]
        _ = t' * t⁻¹ := by group
    have h2 : a'⁻¹ * a ∈ A ⊓ T :=
      ⟨A.mul_mem (A.inv_mem ha') ha, h1 ▸ T.mul_mem ht' (T.inv_mem ht)⟩
    rw [hAT, Subgroup.mem_bot] at h2
    have hae : a = a' := by
      calc a = a' * (a'⁻¹ * a) := by group
        _ = a' := by rw [h2, mul_one]
    have hte : t = t' := by
      rw [hae] at h
      exact mul_left_cancel h
    rw [hae, hte]
  have hncard : ((A : Set G) * (T : Set G)).ncard = (Y : Set G).ncard := by
    rw [← Set.image_mul_prod, hinj.ncard_image, Set.ncard_prod, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hcard
  exact Set.eq_of_subset_of_ncard_le hsub hncard.ge (Set.toFinite _)

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X]

theorem card_mul_of_inf_bot [Finite X] {A B : Subgroup X} (h : A ⊓ B = ⊥) :
    Nat.card ↥((A : Set X) * (B : Set X)) = Nat.card ↥A * Nat.card ↥B := by
  have h1 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set X)
  rw [h1, mul_comm]
  congr 1
  have hinj : Set.InjOn ((↑) : X → X ⧸ B) (A : Set X) := by
    intro a ha a' ha' he
    have : a⁻¹ * a' ∈ B := QuotientGroup.eq.1 he
    have h2 : a⁻¹ * a' ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem ha) ha', this⟩
    rw [h, Subgroup.mem_bot] at h2
    exact inv_mul_eq_one.1 h2
  rw [Nat.card_image_of_injOn hinj]
  rfl

end

end

end CFSG
