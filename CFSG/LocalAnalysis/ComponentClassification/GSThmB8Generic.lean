module

public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedLayerOrbitContainmentTransfer

public section

namespace CFSG.ComponentClassification.GSThmB

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer

namespace Eight

theorem card_le_two_mul_card_inf {G : Type*} [Group G] [Finite G] {A K : Subgroup G}
    (hAK : ∀ y ∈ A, ∀ y' ∈ A, y ∉ K → y' ∉ K → y⁻¹ * y' ∈ K) :
    Nat.card A ≤ 2 * Nat.card ↥(A ⊓ K) := by
  classical
  by_cases hex : ∃ y₀ ∈ A, y₀ ∉ K
  · obtain ⟨y₀, hy₀, hy₀K⟩ := hex
    let f : ↥A → Bool × ↥(A ⊓ K) := fun y =>
      if hy : (y : G) ∈ K then (true, ⟨y, Subgroup.mem_inf.mpr ⟨y.2, hy⟩⟩)
      else (false, ⟨y₀⁻¹ * y, Subgroup.mem_inf.mpr
        ⟨mul_mem (inv_mem hy₀) y.2, hAK y₀ hy₀ y y.2 hy₀K hy⟩⟩)
    have hf : Function.Injective f := by
      intro u v huv
      simp only [f] at huv
      by_cases hu : (u : G) ∈ K <;> by_cases hv : (v : G) ∈ K <;>
        simp only [hu, hv, dite_true, dite_false, Prod.mk.injEq, Bool.false_eq_true,
          Bool.true_eq_false, false_and] at huv
      · have h1 := congrArg Subtype.val huv.2
        exact Subtype.ext h1
      · have h1 := congrArg Subtype.val huv.2
        exact Subtype.ext (mul_left_cancel h1)
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  · push Not at hex
    calc Nat.card A ≤ Nat.card ↥(A ⊓ K) := card_le_of_le (le_inf le_rfl hex)
      _ ≤ 2 * Nat.card ↥(A ⊓ K) := by omega

end Eight

end CFSG.ComponentClassification.GSThmB
