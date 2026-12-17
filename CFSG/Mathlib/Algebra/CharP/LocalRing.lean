module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharP.LocalRing`

Lemmas about notions from `Mathlib.Algebra.CharP.LocalRing` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem fieldAut_pow_three_pow_eq_one {K : Type} [Field K] [Finite K] {p f : ℕ}
    (hf : 1 ≤ f) (hK : Nat.card K = p ^ f) (φ : RingAut K)
    (hφpow : ∀ x : K, φ x = x ^ (p ^ (f / 3 ^ (f.factorization 3)))) :
    φ ^ (3 ^ (f.factorization 3)) = 1 := by
  let q₀ := p ^ (f / 3 ^ (f.factorization 3))
  have hpow : ∀ m : ℕ, ∀ x : K, (φ ^ m) x = x ^ (q₀ ^ m) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        rw [pow_succ']
        change φ ((φ ^ m) x) = x ^ (q₀ ^ (m + 1))
        rw [ih, hφpow, ← pow_mul, pow_succ]
  have hq0pow : q₀ ^ (3 ^ (f.factorization 3)) = p ^ f := by
    dsimp only [q₀]
    rw [← pow_mul, Nat.div_mul_cancel]
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr le_rfl
  have hpowcard : ∀ x : K, x ^ Nat.card K = x := by
    intro x
    have hF : Fintype K := Fintype.ofFinite K
    simp [Nat.card_eq_fintype_card]
  apply RingEquiv.ext
  intro x
  rw [hpow, hq0pow, ← hK]
  exact hpowcard x

end CFSG
