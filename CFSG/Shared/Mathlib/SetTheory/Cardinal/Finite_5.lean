module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace CFSG
universe v

public theorem inv_card_sup {G : Type*} [Group G] {R V : Subgroup G}
    (hVR : V ≤ Subgroup.normalizer (R : Set G)) (hRV : R ⊓ V = ⊥) :
    Nat.card (R ⊔ V : Subgroup G) = Nat.card R * Nat.card V := by
  have hset := Subgroup.coe_mul_of_right_le_normalizer_left R V hVR
  let φ : R × V → (R ⊔ V : Subgroup G) := fun x =>
    ⟨x.1 * x.2, mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have h1 : (x.1 : G) * x.2 = y.1 * y.2 := congrArg Subtype.val hxy
      have h2 : ((y.1 : G))⁻¹ * x.1 = y.2 * (x.2 : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
      have h3 : ((y.1 : G))⁻¹ * x.1 ∈ R ⊓ V :=
        Subgroup.mem_inf.2 ⟨R.mul_mem (R.inv_mem y.1.2) x.1.2,
          h2 ▸ V.mul_mem y.2.2 (V.inv_mem x.2.2)⟩
      rw [hRV, Subgroup.mem_bot, inv_mul_eq_one] at h3
      have h4 : (x.2 : G) = y.2 := by
        rw [← h3] at h1
        exact mul_left_cancel h1
      exact Prod.ext (Subtype.ext h3.symm) (Subtype.ext h4)
    · have hz : (z : G) ∈ ((R ⊔ V : Subgroup G) : Set G) := z.2
      rw [hset] at hz
      obtain ⟨x, hx, v, hv, hxv⟩ := hz
      exact ⟨(⟨x, hx⟩, ⟨v, hv⟩), Subtype.ext hxv⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective φ hφ)).symm

end CFSG
