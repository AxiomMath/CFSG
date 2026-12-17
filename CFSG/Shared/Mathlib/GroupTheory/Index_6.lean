module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.Index

namespace CFSG.ZStar.TransferReduction
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
public theorem odd_card_sup_of_le_normalizer {A B : Subgroup G}
    (hBA : B ≤ Subgroup.normalizer (A : Set G))
    (hA : Odd (Nat.card A)) (hB : Odd (Nat.card B)) :
    Odd (Nat.card ↥(A ⊔ B)) := by
  rw [sup_comm]
  let U : Subgroup G := B ⊔ A
  let A' : Subgroup U := A.subgroupOf U
  let _ : A'.Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hBA
  let inclB : B →* U := Subgroup.inclusion le_sup_left
  let f : B →* U ⧸ A' := (QuotientGroup.mk' A').comp inclB
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective A' q
    have hu : (u : G) ∈ (B : Set G) * (A : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right B A hBA]
      exact u.property
    obtain ⟨b, hb, a, ha, hab⟩ := hu
    refine ⟨⟨b, hb⟩, ?_⟩
    apply QuotientGroup.eq_iff_div_mem.mpr
    change ((b : G) / (u : G) : G) ∈ A
    have hconj := Subgroup.le_normalizer_iff.mp hBA b hb a⁻¹ (A.inv_mem ha)
    rw [← hab]
    simpa [div_eq_mul_inv, mul_assoc] using hconj
  have hquot : Odd (Nat.card (U ⧸ A')) :=
    hB.of_dvd_nat (Subgroup.card_dvd_of_surjective hf)
  have hA' : Nat.card A' = Nat.card A := by
    simpa [A', U] using
      Nat.card_congr (A.subgroupOfEquivOfLe (show A ≤ B ⊔ A from le_sup_right))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A', hA']
  exact hquot.mul hA

end CFSG.ZStar.TransferReduction
