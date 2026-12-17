module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.NormNum.Prime

namespace CFSG.Quasithin.S153Q.Q3A

public theorem card_modEq_fixed {α : Type*} [Finite α] (f : α → α) (hf : f^[5] = id) :
    Nat.card α ≡ Nat.card {a // f a = a} [MOD 5] := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let g : Function.End α := f
  have h5 : g ^ 5 ^ 1 = (1 : Function.End α) := by
    rw [pow_one]
    funext a
    exact congrFun hf a
  have h := Equiv.Perm.card_fixedPoints_modEq (α := α) (f := g) (p := 5) (n := 1) h5
  have e : Nat.card {a // f a = a} = Nat.card ↑(Function.fixedPoints g) :=
    Nat.card_congr (Equiv.refl _)
  rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

end CFSG.Quasithin.S153Q.Q3A

namespace CFSG.StandardType.TableBSymp
variable {K : Type} [Field K]

public theorem exists_orderOf_eq_of_dvd [Finite K] {p : ℕ} [Fact p.Prime] (hpq : p ∣ Nat.card K - 1) :
    ∃ ζ : Kˣ, orderOf ζ = p :=
  exists_prime_orderOf_dvd_card' p (by rw [Nat.card_units]; exact hpq)

end CFSG.StandardType.TableBSymp
