module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BMShape

public section

open scoped commutatorElement

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance

open CFSG.Open CFSG.HardMathSupport.Timmesfeld.Proving

variable {p : ℕ} {S : Type*} [Group S]

theorem exists_mul_ne_mul_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G] [Finite G]
    (hG : ¬ (Nat.card G).Prime) : ∃ a b : G, a * b ≠ b * a := by
  by_contra h
  push Not at h
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
  exact hG IsSimpleGroup.prime_card

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance
