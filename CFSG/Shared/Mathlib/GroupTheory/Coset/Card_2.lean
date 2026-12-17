module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient

namespace CFSG.QuasithinUnique.Vol2Native.L239
variable {Γ : Type*} [Group Γ] {Ω : Type*} [MulAction Γ Ω]

public theorem card_orbit_mul_card_stabilizer (x : Ω) :
    Nat.card (MulAction.orbit Γ x) * Nat.card (MulAction.stabilizer Γ x) = Nat.card Γ := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer Γ x),
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Γ x)]

end CFSG.QuasithinUnique.Vol2Native.L239
