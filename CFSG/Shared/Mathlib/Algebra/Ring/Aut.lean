module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.Ring.Nat

namespace CFSG

public theorem pow_apply_eq_pow_of_frobenius {F : Type} [Field F] {p : ℕ} {σ : F ≃+* F}
    (hσ : ∀ a, σ a = a ^ p) (k : ℕ) (a : F) : (σ ^ k) a = a ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, RingAut.mul_apply, hσ, map_pow, ih, ← pow_mul, ← pow_succ]

end CFSG

namespace CFSG.GH74.GLS.Stage4.Rest.F1Loc

public theorem pow_succ_apply {F : Type} [Field F] (σ : F ≃+* F) (n : ℕ) (z : F) :
    (σ ^ (n + 1)) z = σ ((σ ^ n) z) := by
  rw [pow_succ']
  rfl

end CFSG.GH74.GLS.Stage4.Rest.F1Loc

namespace CFSG.Quasithin.SteinbergCB.GDescent
variable {K : Type*} [Field K] {σ : K ≃+* K} {p : ℕ}

public theorem pow_apply_eq (hσ : ∀ x, σ x = x ^ p) (n : ℕ) (x : K) : (σ ^ n) x = x ^ p ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RingAut.mul_apply, hσ, ih, ← pow_mul, pow_succ, mul_comm]

end CFSG.Quasithin.SteinbergCB.GDescent
