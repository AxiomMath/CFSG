module

public import Mathlib.GroupTheory.SemidirectProduct
public import Init.Core
public import Init.Data.Zero
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SemidirectProduct`

Lemmas about notions from `Mathlib.GroupTheory.SemidirectProduct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem conj_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (h : N ⋊[φ] G) (x : N) :
    h * SemidirectProduct.inl x * h⁻¹ =
      SemidirectProduct.inl (h.left * φ h.right x * h.left⁻¹) := by
  apply SemidirectProduct.ext <;> simp [mul_assoc]

theorem conj_inl_left {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (x : N ⋊[φ] G) (n : N) :
    (x * SemidirectProduct.inl n * x⁻¹).left = x.left * φ x.right n * x.left⁻¹ := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one,
    ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem semidirectProduct_inl_bijective {K H : Type*} [Group K] [Group H]
    [Subsingleton H] (φ : H →* MulAut K) :
    Function.Bijective (SemidirectProduct.inl : K →* K ⋊[φ] H) :=
  ⟨SemidirectProduct.inl_injective, fun x =>
    ⟨x.left, SemidirectProduct.ext rfl (Subsingleton.elim _ _)⟩⟩

theorem uni_inr_mul_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} (g : G) (m : N) :
    (SemidirectProduct.inr g : N ⋊[φ] G) * SemidirectProduct.inl m =
      SemidirectProduct.inl (φ g m) * SemidirectProduct.inr g := by
  rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]

section

lemma finite_semidirect {N G : Type} [Group N] [Group G] [Finite N] [Finite G]
    (ψ : G →* MulAut N) : Finite (N ⋊[ψ] G) :=
  Finite.of_surjective
    (fun q : N × G => (SemidirectProduct.inl q.1 : N ⋊[ψ] G) * SemidirectProduct.inr q.2)
    (fun x => ⟨(x.left, x.right), SemidirectProduct.inl_left_mul_inr_right x⟩)

theorem not_forall_conj_inl {H : Type} [Group H] {σ : MulAut H} (hσ1 : σ ≠ 1) :
    ¬ ∀ k ∈ (SemidirectProduct.inl (φ := MonoidHom.id (MulAut H))).range,
      (SemidirectProduct.inr σ)⁻¹ * k * SemidirectProduct.inr σ = k := by
  intro h
  refine hσ1 (MulEquiv.ext fun y => ?_)
  have h1 := h _ ⟨y, rfl⟩
  rw [← map_inv, ← SemidirectProduct.inl_aut_inv] at h1
  have h2 : σ⁻¹ y = y := SemidirectProduct.inl_injective h1
  calc σ y = σ (σ⁻¹ y) := by rw [h2]
    _ = y := MulAut.apply_inv_self H σ y

section

open SemidirectProduct
variable {G : Type*} {A : Type*} [Group G] [Group A] {φ : A →* MulAut G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem instNormalRangeInl : ((inl : G →* G ⋊[φ] A).range).Normal := by
  rw [range_inl_eq_ker_rightHom]
  exact (rightHom (φ := φ)).normal_ker

end

end

end CFSG
