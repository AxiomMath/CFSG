module

public import CFSG.Quasithin.EmptyFaithful.S153G93DSplit
public import CFSG.Quasithin.EmptyFaithful.S153E58In
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin

namespace S153G93D

open CFSG.Open CFSG.QuasithinUnique CFSG.QuasithinUnique.Vol2Native
open scoped commutatorElement

section General

theorem exists_pow_mem_of_sup {G : Type*} [Group G] {K T : Subgroup G} (hT : IsPGroup 2 T)
    (hTK : T ≤ Subgroup.normalizer (K : Set G)) :
    ∀ x ∈ K ⊔ T, ∃ e : ℕ, x ^ 2 ^ e ∈ K := by
  intro x hx
  obtain ⟨k, hk, t, ht, rfl⟩ := (SignalizerFunctorTheorem.McBride.Near.mem_sup_iff_mul_of_le_normalizer' hTK).mp hx
  have hYn : K ⊔ T ≤ Subgroup.normalizer (K : Set G) := sup_le Subgroup.le_normalizer hTK
  have hnormK : (K.subgroupOf (K ⊔ T)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr hYn
  obtain ⟨e, he⟩ := hT ⟨t, ht⟩
  refine ⟨e, ?_⟩
  let φ : ↥(K ⊔ T) →* ↥(K ⊔ T) ⧸ K.subgroupOf (K ⊔ T) := QuotientGroup.mk' _
  let xk : ↥(K ⊔ T) := ⟨k, Subgroup.mem_sup_left hk⟩
  let xt : ↥(K ⊔ T) := ⟨t, Subgroup.mem_sup_right ht⟩
  have hxk : φ xk = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (by rw [Subgroup.mem_subgroupOf]; exact hk)
  have hxt : xt ^ 2 ^ e = 1 := Subtype.ext (by simpa using congrArg Subtype.val he)
  have h1 : φ ((xk * xt) ^ 2 ^ e) = 1 := by
    rw [map_pow, map_mul, hxk, one_mul, ← map_pow, hxt, map_one]
  have h2 := (QuotientGroup.eq_one_iff _).mp h1
  rw [Subgroup.mem_subgroupOf] at h2
  simpa using h2

end General

section QLevel

variable {G : Type} [Group G] {Γ K : Subgroup G}

theorem minNormal_subgroupOf (hK : IsMinNormalIn Γ K)
    (hnc : ¬ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) :
    (K.subgroupOf Γ).Normal ∧ K.subgroupOf Γ ≠ ⊥ ∧
      (∀ M : Subgroup ↥Γ, M.Normal → M ≤ K.subgroupOf Γ → M = ⊥ ∨ M = K.subgroupOf Γ) ∧
      ∃ x ∈ K.subgroupOf Γ, ∃ y ∈ K.subgroupOf Γ, x * y ≠ y * x := by
  obtain ⟨hKΓ, hKnorm, hK1, hKmin⟩ := hK
  have hKqmap : (K.subgroupOf Γ).map Γ.subtype = K := Subgroup.map_subgroupOf_eq_of_le hKΓ
  have hKqn : (K.subgroupOf Γ).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hKnorm g g.2 n hn
  refine ⟨hKqn, ?_, ?_, ?_⟩
  · intro h
    apply hK1
    rw [← hKqmap, h, Subgroup.map_bot]
  · intro M hM hMK
    have hMK' : M.map Γ.subtype ≤ K := hKqmap ▸ Subgroup.map_mono hMK
    have hnorm : ∀ h ∈ Γ, ∀ k ∈ M.map Γ.subtype, h * k * h⁻¹ ∈ M.map Γ.subtype := by
      rintro h hh _ ⟨m, hm, rfl⟩
      exact ⟨⟨h, hh⟩ * m * ⟨h, hh⟩⁻¹, hM.conj_mem m hm ⟨h, hh⟩, rfl⟩
    rcases hKmin _ hMK' hnorm with h | h
    · exact Or.inl ((Subgroup.map_eq_bot_iff_of_injective M Γ.subtype_injective).mp h)
    · refine Or.inr (Subgroup.map_injective Γ.subtype_injective ?_)
      rw [h, hKqmap]
  · by_contra hall
    push Not at hall
    apply hnc
    intro x hx y hy
    exact congrArg Subtype.val (hall ⟨x, hKΓ hx⟩ (Subgroup.mem_subgroupOf.mpr hx)
      ⟨y, hKΓ hy⟩ (Subgroup.mem_subgroupOf.mpr hy))

theorem exists_twoStruct_of_minNormal [Finite G] (h38 : A38ForSQTKCat) (hS : A38TypesSimple)
    (hq : G64.IsQuotientOfSQTKCat ↥Γ) (hO2 : pCoreOf 2 Γ = ⊥) (hK : IsMinNormalIn Γ K)
    (hnc : ¬ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) :
    CFSG.IsComponent (K.subgroupOf Γ) ∨
      ∃ (N N' : Subgroup ↥Γ) (g : ↥Γ), TwoStruct (K.subgroupOf Γ) N N' g := by
  obtain ⟨hKqn, hKq1, hKqmin, hncq⟩ := minNormal_subgroupOf hK hnc
  exact exists_twoStruct h38 hS (S153G93.isQuotientOfSQTKTC_of_cat hq) (pCore_eq_bot_of_pCoreOf hO2)
    hKqn hKq1 hKqmin hncq

theorem simple_of_component (hK : IsMinNormalIn Γ K) (hnc : ¬ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hc : CFSG.IsComponent (K.subgroupOf Γ)) : IsSimpleGroup ↥K ∧ CFSG.IsQuasisimple ↥K := by
  obtain ⟨hKqn, -, hKqmin, hncq⟩ := minNormal_subgroupOf hK hnc
  have hZ := inf_centralizer_eq_bot hKqn hKqmin hncq
  have hcenter : Subgroup.center ↥(K.subgroupOf Γ) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_bot]
    have h1 : (z : ↥Γ) ∈ K.subgroupOf Γ ⊓ Subgroup.centralizer (K.subgroupOf Γ : Set ↥Γ) := by
      refine ⟨z.2, ?_⟩
      show (z : ↥Γ) ∈ Subgroup.centralizer (K.subgroupOf Γ : Set ↥Γ)
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have := Subgroup.mem_center_iff.mp hz ⟨y, hy⟩
      exact congrArg Subtype.val this
    rw [hZ, Subgroup.mem_bot] at h1
    exact Subtype.ext h1
  have e : ↥(K.subgroupOf Γ) ≃* ↥K := Subgroup.subgroupOfEquivOfLe hK.1
  have hquasi : CFSG.IsQuasisimple ↥K := CFSG.LocalCores.isQuasisimple_of_mulEquiv e hc.1
  have hsimple : IsSimpleGroup ↥(K.subgroupOf Γ) := isSimpleGroup_of_quasisimple_center hc.1 hcenter
  exact ⟨e.symm.isSimpleGroup, hquasi⟩

end QLevel

end S153G93D

end CFSG.Quasithin
