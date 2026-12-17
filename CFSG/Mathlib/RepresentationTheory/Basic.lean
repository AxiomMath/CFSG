module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.RepresentationTheory.Maschke

/-!
# Supplementary lemmas for `Mathlib.RepresentationTheory.Basic`

Lemmas about notions from `Mathlib.RepresentationTheory.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Finset
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem rep_inv_apply (ρ : Representation (ZMod 2) Γ V) (g : Γ) (y : V) :
    ρ g⁻¹ (ρ g y) = y := by
  simp

end

section

open Finset
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (ρ : Representation (ZMod 2) Γ V)

theorem rho_apply_inv_apply (g : Γ) (z : V) : ρ g (ρ g⁻¹ z) = z := by
  simp

end

section

theorem c2slomqma9_finrank_range_conj {G k V : Type*} [Group G] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {z : G} (g y : G)
    (hz : z = g * y * g⁻¹) :
    Module.finrank k (LinearMap.range (ρ z - 1)) =
      Module.finrank k (LinearMap.range (ρ y - 1)) := by
  subst hz
  have hconj : ρ (g * y * g⁻¹) - 1 = ρ g * (ρ y - 1) * ρ (g⁻¹) := by
    rw [map_mul, map_mul]
    have h2 : ρ g * ρ (g⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc ρ g * ρ y * ρ (g⁻¹) - 1 = (ρ g * ρ y - ρ g) * ρ (g⁻¹) := by rw [sub_mul, h2]
      _ = ρ g * (ρ y - 1) * ρ (g⁻¹) := by rw [mul_sub, mul_one]
  have hsurj : Function.Surjective (ρ (g⁻¹)) := fun b =>
    ⟨ρ g b, by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]⟩
  have hrange : LinearMap.range (ρ g * (ρ y - 1) * ρ (g⁻¹)) =
      (LinearMap.range (ρ y - 1)).map (ρ g) := by
    rw [show ρ g * (ρ y - 1) * ρ (g⁻¹) =
      (ρ g).comp ((ρ y - 1).comp (ρ (g⁻¹))) from rfl]
    rw [LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hleft : Function.LeftInverse (ρ (g⁻¹)) (ρ g) := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hright : Function.RightInverse (ρ (g⁻¹)) (ρ g) := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective (ρ g) ⟨hleft.injective, hright.surjective⟩
  rw [hconj, hrange]
  exact e.finrank_map_eq (LinearMap.range (ρ y - 1))

theorem finrank_range_rep_conj_sub_one {G k V : Type*} [Group G] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (g y : G) :
    Module.finrank k (LinearMap.range (ρ (g * y * g⁻¹) - 1)) =
      Module.finrank k (LinearMap.range (ρ y - 1)) := by
  have hconj : ρ (g * y * g⁻¹) - 1 = ρ g * (ρ y - 1) * ρ (g⁻¹) := by
    rw [map_mul, map_mul]
    have h2 : ρ g * ρ (g⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc ρ g * ρ y * ρ (g⁻¹) - 1 = (ρ g * ρ y - ρ g) * ρ (g⁻¹) := by rw [sub_mul, h2]
      _ = ρ g * (ρ y - 1) * ρ (g⁻¹) := by rw [mul_sub, mul_one]
  have hsurj : Function.Surjective (ρ (g⁻¹)) := fun b =>
    ⟨ρ g b, by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]⟩
  have hrange : LinearMap.range (ρ g * (ρ y - 1) * ρ (g⁻¹)) =
      (LinearMap.range (ρ y - 1)).map (ρ g) := by
    rw [show ρ g * (ρ y - 1) * ρ (g⁻¹) =
      (ρ g).comp ((ρ y - 1).comp (ρ (g⁻¹))) from rfl]
    rw [LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hleft : Function.LeftInverse (ρ (g⁻¹)) (ρ g) := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hright : Function.RightInverse (ρ (g⁻¹)) (ρ g) := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective (ρ g) ⟨hleft.injective, hright.surjective⟩
  rw [hconj, hrange]
  exact e.finrank_map_eq (LinearMap.range (ρ y - 1))

theorem maschke_zmod {p : ℕ} [Fact p.Prime] {D : Type*} [Group D] [Finite D]
    (hD : Nat.Coprime p (Nat.card D)) {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (ρ : Representation (ZMod p) D M) (N : Submodule (ZMod p) M)
    (hN : ∀ d, ∀ x ∈ N, ρ d x ∈ N) :
    ∃ N' : Submodule (ZMod p) M, (∀ d, ∀ x ∈ N', ρ d x ∈ N') ∧ IsCompl N N' := by
  have : NeZero (Nat.card D : ZMod p) :=
    ⟨fun h => ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hD) ((ZMod.natCast_eq_zero_iff _ _).1 h)⟩
  obtain ⟨σ', hσ'⟩ := ComplementedLattice.exists_isCompl
    (⟨N, fun d _ hx => hN d _ hx⟩ : Subrepresentation ρ)
  refine ⟨σ'.toSubmodule, fun d x hx => σ'.apply_mem_toSubmodule d hx, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hσ' ⊢
  exact ⟨congrArg Subrepresentation.toSubmodule hσ'.1,
    congrArg Subrepresentation.toSubmodule hσ'.2⟩

lemma natq_rho_comm {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ρ : Representation (ZMod 2) G V} {c l : G} (hcl : c * l = l * c) (y : V) :
    ρ c (ρ l y) = ρ l (ρ c y) := by
  have h : (ρ c : V →ₗ[ZMod 2] V) * ρ l = ρ l * ρ c := by
    rw [← map_mul, hcl, map_mul]
  simpa only [mul_apply_eq_comp] using congrArg (fun f : V →ₗ[ZMod 2] V => f y) h

lemma repApplyInv {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V) (g : G) (x : V) : ρ g (ρ g⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

lemma repInvApply {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V) (g : G) (x : V) : ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

lemma representation_flip_linHom_dual_comm
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    ((LinearMap.BilinForm.flipHom :
        LinearMap.BilinForm ℂ V ≃ₗ[ℂ] LinearMap.BilinForm ℂ V).toLinearMap).comp
        ((Representation.linHom ρ ρ.dual) g) =
      ((Representation.linHom ρ ρ.dual) g).comp
        ((LinearMap.BilinForm.flipHom :
          LinearMap.BilinForm ℂ V ≃ₗ[ℂ] LinearMap.BilinForm ℂ V).toLinearMap) := by
  ext B x y
  simp [Representation.linHom_apply, LinearMap.BilinForm.flip_apply, Module.Dual.transpose_apply]

lemma representation_linHom_dual_apply_eq_comp
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G)
    (B : LinearMap.BilinForm ℂ V) :
    (Representation.linHom ρ ρ.dual g) B =
      B.comp (ρ g⁻¹) (ρ g⁻¹) := by
  ext x y
  rfl

lemma w183_rho_mul_apply {G : Type} [Group G] {N : Type} [AddCommGroup N]
    [Module (ZMod 2) N] (ρ : Representation (ZMod 2) G N) (a b : G) (x : N) :
    ρ (a * b) x = ρ a (ρ b x) := by
  rw [map_mul, mul_apply_eq_comp]

section

open Module
variable {k : Type*} {G : Type*} {V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem injective_rho (ρ : Representation k G V) (g : G) : Function.Injective (ρ g) := by
  intro a b hab
  have h := congrArg (ρ g⁻¹) hab
  rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self, one_apply_eq_self] at h

end

section

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem glRep_mul_apply (ρ : Representation (ZMod 2) G V) (a b : G) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by
  rw [map_mul, mul_apply_eq_comp]

end

end

end CFSG
