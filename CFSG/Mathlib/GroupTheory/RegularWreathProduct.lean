module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.RegularWreathProduct`

Lemmas about notions from `Mathlib.GroupTheory.RegularWreathProduct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_wreath_s3 :
    Nat.card (Equiv.Perm (Fin 3) ≀ᵣ Multiplicative (ZMod 2)) = 72 := by
  rw [RegularWreathProduct.card]
  have h1 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 2
  rw [h1, h2]
  norm_num

section

theorem wreath_central_card {A Q : Type} [Group A] [Group Q] [Finite A] [Nontrivial A]
    (D : Subgroup (A ≀ᵣ Q)) (hc : ∀ x ∈ D, ∀ y : A ≀ᵣ Q, x * y = y * x) :
    Nat.card D ≤ Nat.card A := by
  classical
  have key : ∀ x : A ≀ᵣ Q, (∀ y : A ≀ᵣ Q, x * y = y * x) →
      x.right = 1 ∧ ∀ k, x.left k = x.left 1 := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have hq : x.right = 1 := by
      by_contra hq
      have h := congrArg (fun w : A ≀ᵣ Q => w.left 1)
        (hx ⟨fun k => if k = 1 then a else 1, 1⟩)
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, inv_one, mul_one, one_mul,
        inv_eq_one, hq, ite_true, ite_false] at h
      exact ha (by simpa using h.symm)
    refine ⟨hq, fun k => ?_⟩
    have h := congrArg (fun w : A ≀ᵣ Q => w.left 1) (hx ⟨1, k⁻¹⟩)
    simpa [hq] using h.symm
  refine Nat.card_le_card_of_injective (fun d : D => (d : A ≀ᵣ Q).left 1) fun d₁ d₂ h => ?_
  obtain ⟨hr₁, hl₁⟩ := key d₁ (hc d₁ d₁.2)
  obtain ⟨hr₂, hl₂⟩ := key d₂ (hc d₂ d₂.2)
  refine Subtype.ext (RegularWreathProduct.ext (funext fun k => ?_) (hr₁.trans hr₂.symm))
  rw [hl₁ k, hl₂ k]
  exact h

end

end CFSG
