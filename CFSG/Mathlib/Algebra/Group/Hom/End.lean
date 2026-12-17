module

public import Mathlib.Algebra.Group.Hom.End

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Hom.End`

Lemmas about notions from `Mathlib.Algebra.Group.Hom.End` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem rep_mul_apply {Γ X : Type*} [Group Γ] [AddCommGroup X] (ρ : Γ →* AddMonoid.End X)
    (g h : Γ) (x : X) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

theorem rep_one_apply {Γ X : Type*} [Group Γ] [AddCommGroup X] (ρ : Γ →* AddMonoid.End X)
    (x : X) : ρ 1 x = x := by
  rw [map_one]
  rfl

section

variable {V : Type*} [AddCommGroup V]

theorem two_eq_zero_end (hV : ∀ v : V, v + v = 0) : (2 : AddMonoid.End V) = 0 := by
  ext v
  rw [AddMonoid.End.ofNat_apply, two_nsmul, hV]
  rfl

end

end CFSG

end

namespace CFSG.Quasithin.Om4Model

public theorem rep_inv_apply {Γ X : Type*} [Group Γ] [AddCommGroup X] (ρ : Γ →* AddMonoid.End X)
    (g : Γ) (x : X) : ρ g⁻¹ (ρ g x) = x := by
  rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply]

end CFSG.Quasithin.Om4Model
