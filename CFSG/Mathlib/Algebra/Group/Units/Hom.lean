module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Units.Hom`

Lemmas about notions from `Mathlib.Algebra.Group.Units.Hom` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem center_trivial_of_mulEquiv {Q M : Type*} [Group Q] [Group M] (e : Q ≃* M)
    (h : ∀ z : M, (∀ y, z * y = y * z) → z = 1) (z : Q) (hz : ∀ y, z * y = y * z) : z = 1 := by
  have : e z = 1 := h (e z) fun y => by
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hz y]
  exact e.injective (this.trans (map_one e).symm)

theorem exists_descent_mulEquiv {W D : Type*} [Group W] [Group D] (β : W →* D)
    (hβ : Function.Surjective β) (f : W ≃* W) (hf : ∀ w, β (f w) = 1 ↔ β w = 1) :
    ∃ y : D ≃* D, ∀ w, y (β w) = β (f w) := by
  have hmap : β.ker.map f.toMonoidHom = β.ker := by
    ext d
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hf w).2 hw
    · intro hd
      refine ⟨f.symm d, ?_, by simp⟩
      exact (hf (f.symm d)).1 (by rw [f.apply_symm_apply]; exact hd)
  let e1 := QuotientGroup.quotientKerEquivOfSurjective β hβ
  let e2 := QuotientGroup.congr β.ker β.ker f hmap
  refine ⟨e1.symm.trans (e2.trans e1), fun w => ?_⟩
  have h1 : e1.symm (β w) = (w : W ⧸ β.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  show e1 (e2 (e1.symm (β w))) = β (f w)
  rw [h1]
  rfl

section

theorem exists_mulEquiv_of_ker_eq {A B C : Type*} [Group A] [Group B] [Group C] (f : A →* B)
    (g : A →* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ a, f a = 1 ↔ g a = 1) : ∃ γ : B ≃* C, ∀ a, γ (f a) = g a := by
  have hk : f.ker = g.ker := by
    ext a
    exact hker a
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg)), fun a => ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f a) =
      (QuotientGroup.mk a : A ⧸ f.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [MulEquiv.trans_apply, h1]
  rfl

lemma mulEquiv_map_ne_one {S S' : Type} [Group S] [Group S']
    (e : S ≃* S') {x : S} (hx : x ≠ 1) : e x ≠ 1 := by
  intro h
  apply hx
  apply e.injective
  simpa using h

end

end CFSG
