module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LiftOffenderDefs
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LiftBridge
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesCentralQuotient
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.RepresentationTheory.Irreducible

public section

namespace CFSG.QuasithinUnique.Setup.Lift

open CFSG.QuasithinUnique.Setup.Offender CFSG.QuasithinUnique.Setup.SL2Modules CFSG.QuasithinUnique
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement
open Projectivization

section Transport

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

theorem toUnits_sup (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W)) :
    toUnits (L₀ ⊔ A₀) = toUnits L₀ ⊔ toUnits A₀ := by
  unfold toUnits
  have hr : (unitsEquiv (ZMod 2) W).toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.2 (unitsEquiv (ZMod 2) W).surjective
  exact (Subgroup.comap_sup_eq_of_le_range (unitsEquiv (ZMod 2) W).toMonoidHom (H := L₀) (K := A₀)
    (by rw [hr]; exact le_top) (by rw [hr]; exact le_top)).symm

theorem toUnits_le_iff {L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W)} :
    toUnits A₀ ≤ toUnits L₀ ↔ A₀ ≤ L₀ := by
  constructor
  · intro h a ha
    have : (unitsEquiv (ZMod 2) W).symm a ∈ toUnits A₀ := by
      show unitsEquiv (ZMod 2) W ((unitsEquiv (ZMod 2) W).symm a) ∈ A₀
      rw [MulEquiv.apply_symm_apply]
      exact ha
    have h2 := h this
    have h3 : unitsEquiv (ZMod 2) W ((unitsEquiv (ZMod 2) W).symm a) ∈ L₀ := h2
    rwa [MulEquiv.apply_symm_apply] at h3
  · intro h u hu
    exact h hu

@[expose] noncomputable def supEquiv (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W)) :
    ↥(L₀ ⊔ A₀) ≃* ↥(toUnits L₀ ⊔ toUnits A₀) :=
  (toUnitsEquiv (L₀ ⊔ A₀)).symm.trans (MulEquiv.subgroupCongr (toUnits_sup L₀ A₀))

theorem supEquiv_val (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W)) (y : ↥(L₀ ⊔ A₀)) :
    ((supEquiv L₀ A₀ y : ↥(toUnits L₀ ⊔ toUnits A₀)) : (Module.End (ZMod 2) W)ˣ) =
      (unitsEquiv (ZMod 2) W).symm (y : W ≃ₗ[ZMod 2] W) := rfl

theorem natCard_fixed_toUnits (A₀ : Subgroup (W ≃ₗ[ZMod 2] W)) :
    Nat.card {w : W // ∀ a ∈ toUnits A₀, a.val w = w} =
      Nat.card ↥(fixSub (MonoidHom.id (W ≃ₗ[ZMod 2] W)) A₀) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun w => forall_toUnits_iff A₀ w)

theorem map_subgroupOf_toUnits (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W)) {G' : Type*} [Group G']
    (θU : ↥(toUnits L₀) ≃* G') :
    (A₀.subgroupOf L₀).map ((toUnitsEquiv L₀).symm.trans θU).toMonoidHom =
      ((toUnits A₀).subgroupOf (toUnits L₀)).map θU.toMonoidHom := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(toUnitsEquiv L₀).symm x, ?_, rfl⟩
    show unitsEquiv (ZMod 2) W ((toUnitsEquiv L₀).symm x).1 ∈ A₀
    have h1 := toUnitsEquiv_apply L₀ ((toUnitsEquiv L₀).symm x)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]
    exact hx
  · rintro ⟨l, hl, rfl⟩
    refine ⟨toUnitsEquiv L₀ l, ?_, ?_⟩
    · show ((toUnitsEquiv L₀ l : ↥L₀) : W ≃ₗ[ZMod 2] W) ∈ A₀
      rw [toUnitsEquiv_apply]
      exact hl
    · simp

theorem map_sup_subgroupOf_toUnits (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W))
    (B : Subgroup (W ≃ₗ[ZMod 2] W)) {G' : Type*} [Group G']
    (ψU : ↥(toUnits L₀ ⊔ toUnits A₀) ≃* G') :
    (B.subgroupOf (L₀ ⊔ A₀)).map ((supEquiv L₀ A₀).trans ψU).toMonoidHom =
      ((toUnits B).subgroupOf (toUnits L₀ ⊔ toUnits A₀)).map ψU.toMonoidHom := by
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨supEquiv L₀ A₀ y, ?_, rfl⟩
    show unitsEquiv (ZMod 2) W ((supEquiv L₀ A₀ y : ↥(toUnits L₀ ⊔ toUnits A₀)) :
      (Module.End (ZMod 2) W)ˣ) ∈ B
    rw [supEquiv_val, MulEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(supEquiv L₀ A₀).symm u, ?_, by simp⟩
    show ((supEquiv L₀ A₀).symm u : W ≃ₗ[ZMod 2] W) ∈ B
    have h1 := supEquiv_val L₀ A₀ ((supEquiv L₀ A₀).symm u)
    rw [MulEquiv.apply_symm_apply] at h1
    have h2 : unitsEquiv (ZMod 2) W (u : (Module.End (ZMod 2) W)ˣ) ∈ B := hu
    rw [h1, MulEquiv.apply_symm_apply] at h2
    exact h2


theorem central_quotient_SL2_alternatives_GL
    {n : ℕ} (hn : 2 ≤ n) {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ n) [Fintype (ℙ F (Fin 2 → F))] [DecidableEq (ℙ F (Fin 2 → F))]
    [Finite W] (L₀ A₀ : Subgroup (W ≃ₗ[ZMod 2] W))
    (hirr : Nontrivial W ∧ ∀ U : Submodule (ZMod 2) W,
      (∀ x ∈ L₀, ∀ u ∈ U, x u ∈ U) → U = ⊥ ∨ U = ⊤)
    (hLperf : Group.IsPerfect ↥L₀) (α₀ : (↥L₀ ⧸ Subgroup.center ↥L₀) ≃* SL(2, F))
    [CFSG.IsElementaryAbelian 2 ↥A₀] (hA1 : A₀ ≠ ⊥)
    (hAN : A₀ ≤ Subgroup.normalizer (L₀ : Set (W ≃ₗ[ZMod 2] W)))
    (hquad : ∀ a ∈ A₀, ∀ b ∈ A₀, ∀ w, b (a w - w) = a w - w)
    (hoff : Nat.card W ≤ weight (MonoidHom.id (W ≃ₗ[ZMod 2] W)) A₀) :
    Subgroup.center ↥L₀ = ⊥ ∧
      ∃ θ : ↥L₀ ≃* SL(2, F), (∀ x : ↥L₀, θ x = α₀ (QuotientGroup.mk x)) ∧
        (NaturalAlt L₀ A₀ θ ∨ DeletedAlt n L₀ A₀ θ) ∧
        weight (MonoidHom.id (W ≃ₗ[ZMod 2] W)) A₀ = Nat.card W := by
  classical
  have hcenmap := center_map_mulEquiv (toUnitsEquiv L₀)
  let αU : (↥(toUnits L₀) ⧸ Subgroup.center ↥(toUnits L₀)) ≃* SL(2, F) :=
    (QuotientGroup.congr (Subgroup.center ↥(toUnits L₀)) (Subgroup.center ↥L₀)
      (toUnitsEquiv L₀) hcenmap).trans α₀
  have : CFSG.IsElementaryAbelian 2 ↥(toUnits A₀) :=
    Quasithin.H13.NQBlock.isElementaryAbelian_of_mulEquiv_symm (toUnitsEquiv A₀) inferInstance
  have hirrU : (repOfSubgroup (toUnits L₀)).IsIrreducible := by
    rw [SL2Modules.isIrreducible_iff]
    refine ⟨hirr.1, fun U hU => hirr.2 U (fun x hx u hu => ?_)⟩
    have hmem : (unitsEquiv (ZMod 2) W).symm x ∈ toUnits L₀ := by
      show unitsEquiv (ZMod 2) W ((unitsEquiv (ZMod 2) W).symm x) ∈ L₀
      rw [MulEquiv.apply_symm_apply]
      exact hx
    have := hU ⟨_, hmem⟩ u hu
    rwa [repOfSubgroup_apply, ← unitsEquiv_apply, MulEquiv.apply_symm_apply] at this
  have hLperfU : Group.IsPerfect ↥(toUnits L₀) := isPerfect_of_equiv (toUnitsEquiv L₀).symm hLperf
  have hA1U : toUnits A₀ ≠ ⊥ := by
    intro h
    apply hA1
    rw [eq_bot_iff]
    intro a ha
    have hmem : (unitsEquiv (ZMod 2) W).symm a ∈ toUnits A₀ := by
      show unitsEquiv (ZMod 2) W ((unitsEquiv (ZMod 2) W).symm a) ∈ A₀
      rw [MulEquiv.apply_symm_apply]
      exact ha
    rw [h, Subgroup.mem_bot] at hmem
    have : a = 1 := by
      have := congrArg (unitsEquiv (ZMod 2) W) hmem
      rwa [MulEquiv.apply_symm_apply, map_one] at this
    rw [this]
    exact Subgroup.one_mem _
  have hoffU : Nat.card W ≤ Nat.card ↥(toUnits A₀) *
      Nat.card {w : W // ∀ a ∈ toUnits A₀, a.val w = w} := by
    rw [natCard_toUnits, natCard_fixed_toUnits]
    exact hoff
  obtain ⟨hcenU, θU, hθU, halt, hwU⟩ := central_quotient_SL2_quadratic_offender_alternatives hn hF
    (toUnits L₀) hirrU hLperfU αU (toUnits A₀) hA1U (toUnits_normalizer hAN)
    (fun a ha b hb w => hquad _ ha _ hb w) hoffU
  have hcenter : Subgroup.center ↥L₀ = ⊥ := by
    rw [← hcenmap, hcenU, Subgroup.map_bot]
  refine ⟨hcenter, (toUnitsEquiv L₀).symm.trans θU, ?_, ?_, ?_⟩
  · intro x
    show θU ((toUnitsEquiv L₀).symm x) = α₀ (QuotientGroup.mk x)
    rw [hθU]
    show α₀ (QuotientGroup.congr (Subgroup.center ↥(toUnits L₀)) (Subgroup.center ↥L₀)
      (toUnitsEquiv L₀) hcenmap (QuotientGroup.mk ((toUnitsEquiv L₀).symm x))) = _
    have h := QuotientGroup.congr_mk (Subgroup.center ↥(toUnits L₀)) (Subgroup.center ↥L₀)
      (toUnitsEquiv L₀) hcenmap ((toUnitsEquiv L₀).symm x)
    rw [MulEquiv.apply_symm_apply] at h
    exact congrArg α₀ h
  · rcases halt with ⟨hAL, -, β, hβ, ℓ, hℓ, hAℓ, -, -, -⟩ |
      ⟨hnAL, hn2, -, -, hΩ5, ψ, β, hψ1, hψ2, hψ3, hψ4⟩
    · left
      refine ⟨toUnits_le_iff.1 hAL, β, fun x w => ?_, ℓ, hℓ, fun g => ?_⟩
      · have h := hβ ((toUnitsEquiv L₀).symm x) w
        rw [toUnitsEquiv_symm_val] at h
        exact h
      · rw [map_subgroupOf_toUnits L₀ A₀ θU]
        exact hAℓ g
    · right
      refine ⟨fun h => hnAL (toUnits_le_iff.2 h), hn2, hΩ5, (supEquiv L₀ A₀).trans ψ, β,
        ?_, ?_, ?_, ?_⟩
      · intro x h
        have key : (supEquiv L₀ A₀ ⟨x, h⟩ : ↥(toUnits L₀ ⊔ toUnits A₀)) =
            ⟨((toUnitsEquiv L₀).symm x).1,
              Subgroup.mem_sup_left ((toUnitsEquiv L₀).symm x).2⟩ := Subtype.ext rfl
        show ψ (supEquiv L₀ A₀ ⟨x, h⟩) = _
        rw [key]
        exact hψ1 _ _
      · intro y w
        have h := hψ2 (supEquiv L₀ A₀ y) w
        rw [supEquiv_val, ← unitsEquiv_apply, MulEquiv.apply_symm_apply] at h
        exact h
      · rw [map_sup_subgroupOf_toUnits L₀ A₀ L₀ ψ]
        exact hψ3
      · rw [map_sup_subgroupOf_toUnits L₀ A₀ A₀ ψ]
        exact hψ4
  · unfold CFSG.QuasithinUnique.Setup.Offender.weight
    rw [← natCard_toUnits, ← natCard_fixed_toUnits]
    exact hwU

end Transport

end CFSG.QuasithinUnique.Setup.Lift
