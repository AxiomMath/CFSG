module

public import CFSG.Quasithin.EmptyFaithful.SzF53MTab

public section

namespace CFSG.Quasithin.F53Mod

open Equiv

theorem nat3_fixW_eq_bot_of_order_three {σ : Perm (Fin 3)} (h1 : σ ≠ 1) (h3 : σ ^ 3 = 1) :
    fixW nat3 (Subgroup.zpowers σ) = ⊥ := by
  have h2 : σ ^ 2 ≠ 1 := by
    intro h
    apply h1
    calc σ = σ ^ 3 * (σ ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h]; simp
  have hi := idx_mul_card nat3 σ
  have h0 := idx_nat3 σ
  simp only [h1, h2, ite_false] at h0
  rw [h0, card_nat3, ← card_fixW_zpowers] at hi
  exact Subgroup.card_eq_one.mp (by omega)

end CFSG.Quasithin.F53Mod
