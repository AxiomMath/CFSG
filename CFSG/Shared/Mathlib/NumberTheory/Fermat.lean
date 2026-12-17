module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Simproc.Factors

namespace CFSG

public theorem not_dvd_pow_sub_one {p a k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ¬ p ∣ (p ^ a) ^ k - 1 := by
  intro h
  have h1 : p ∣ (p ^ a) ^ k := by
    rw [← pow_mul]
    exact dvd_pow_self p (by positivity)
  have h2 : 1 ≤ (p ^ a) ^ k := Nat.one_le_pow _ _ (pow_pos hp.pos _)
  have h3 := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self h2] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

end CFSG
