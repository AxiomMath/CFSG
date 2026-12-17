module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Div.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.PrimeFin`

Lemmas about notions from `Mathlib.Data.Nat.PrimeFin` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_primeFactors_twelve : (Nat.primeFactors 12).card ≤ 2 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
  exact (Finset.card_union_le _ _).trans (by simp)

theorem card_primeFactors_two_three (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 ^ a * 3 ^ b).primeFactors.card ≤ 2 := by
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow ha Nat.prime_two, Nat.primeFactors_prime_pow hb Nat.prime_three]
  exact (Finset.card_union_le _ _).trans (by simp)

/-- If all prime divisors of `n` equal `p`, then `n` is a power of `p`. -/
lemma exists_pow_of_primeFactors_subset_singleton {n : ℕ} (hn : n ≠ 0) {p : ℕ}
    (hp : ∀ r : ℕ, r ∈ n.primeFactors → r = p) : ∃ k : ℕ, n = p ^ k := by
  let S : Finset ℕ := n.primeFactors
  have hmain : n = (p ^ n.factorization p) ^ S.card := by
    calc
      n = ∏ r ∈ S, r ^ n.factorization r := by
        simpa [S] using (Nat.prod_primeFactors_pow_factorization hn)
      _ = ∏ r ∈ S, p ^ n.factorization p := by
        apply Finset.prod_congr rfl
        intro r hr
        have hrp : r = p := hp r hr
        simp [hrp]
      _ = (p ^ n.factorization p) ^ S.card := by
        simp
  exact ⟨n.factorization p * S.card, by
    rw [pow_mul]
    exact hmain⟩

theorem s16k_not_pow_dvd (N r : ℕ) (hr : 0 < r) (S T : Finset ℕ) (hN : N ≠ 0)
    (hS : N.primeFactors = S) (hS' : ∀ q ∈ S, q ∉ T → ¬ q ^ r ∣ N) :
    ∀ p : ℕ, p.Prime → p ∉ T → ¬ p ^ r ∣ N := by
  intro p hp hpT h
  have hmem : p ∈ S := by
    rw [← hS]
    exact Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by omega)).trans h, hN⟩
  exact hS' p hmem hpT h

end CFSG
