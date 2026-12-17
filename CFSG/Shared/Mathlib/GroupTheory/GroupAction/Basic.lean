module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import CFSG.GroupTheory.PCore.Construction
import CFSG.Mathlib.GroupTheory.GroupAction.Basic

namespace CFSG.BrauerLinearThree.TenFourGroup
open scoped Classical
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
public theorem commute_of_mem_sup {V W : Subgroup A} (hVab : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hWab : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hVW : ∀ v ∈ V, ∀ w ∈ W, v * w = w * v)
    {x y : A} (hx : x ∈ V ⊔ W) (hy : y ∈ V ⊔ W) : x * y = y * x := by
  have hVc : V ≤ Subgroup.centralizer (W : Set A) := fun v hv =>
    Subgroup.mem_centralizer_iff.mpr fun w hw => (hVW v hv w hw).symm
  obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ :=
    GroupTheory.exists_mul_of_mem_sup_of_le_centralizer hVc hx
  obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ :=
    GroupTheory.exists_mul_of_mem_sup_of_le_centralizer hVc hy
  calc v₁ * w₁ * (v₂ * w₂) = (v₁ * v₂) * (w₁ * w₂) := by
        rw [mul_assoc, ← mul_assoc w₁, ← hVW v₂ hv₂ w₁ hw₁, mul_assoc, mul_assoc]
    _ = (v₂ * v₁) * (w₂ * w₁) := by rw [hVab v₁ hv₁ v₂ hv₂, hWab w₁ hw₁ w₂ hw₂]
    _ = v₂ * w₂ * (v₁ * w₁) := by
        rw [mul_assoc, ← mul_assoc v₁, hVW v₁ hv₁ w₂ hw₂, mul_assoc, mul_assoc]

end CFSG.BrauerLinearThree.TenFourGroup

namespace CFSG.ClassicalInvolution.Disconnected.AschTight
variable {G : Type} [Group G]

public theorem mul_self_mem_of_mem_sup_zpowers {R : Subgroup G} {t : G} (ht : t * t = 1)
    (htN : t ∈ Subgroup.normalizer (R : Set G)) {x : G} (hx : x ∈ R ⊔ Subgroup.zpowers t) :
    x * x ∈ R := by
  rcases mem_or_mul_mem_of_mem_sup ht htN hx with h | h
  · exact R.mul_mem h h
  · have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
    have hconj : t * (x * t) * t⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.mp htN _).mp h
    have e : x * t * (t * (x * t) * t⁻¹) = x * x := by
      rw [ht']
      simp only [mul_assoc]
      rw [ht, mul_one, ← mul_assoc t t x, ht, one_mul]
    rw [← e]
    exact R.mul_mem h hconj

end CFSG.ClassicalInvolution.Disconnected.AschTight
