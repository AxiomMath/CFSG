module

public import Init.Core
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.Padics.PadicVal.Defs`

Lemmas about notions from `Mathlib.NumberTheory.Padics.PadicVal.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  simp only [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hb).mp ((pow_multiplicity_dvd p a).trans h)

theorem padicValNat_list_prod {p : ℕ} [Fact p.Prime] (l : List ℕ)
    (h : ∀ x ∈ l, x ≠ 0) :
    padicValNat p l.prod = (l.map (padicValNat p)).sum := by
  induction l with
  | nil => simp [Nat.padicValNat_def]
  | cons x xs ih =>
      have hx : x ≠ 0 := h x (by simp)
      have hxs : xs.prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h0
        exact h 0 (by simp [h0]) rfl
      have hmul : padicValNat p (x * xs.prod) = padicValNat p x + padicValNat p xs.prod := by
        simp only [Nat.padicValNat_def]
        rw [Nat.multiplicity_mul (p := p) hx hxs]
      rw [List.prod_cons, List.map_cons, List.sum_cons, hmul,
        ih (fun y hy => h y (by simp [hy]))]

lemma padicValNat_mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul ha hb]

theorem padicValNat_pow' {p : ℕ} [Fact p.Prime] (a n : ℕ) :
    padicValNat p (a ^ n) = n * padicValNat p a := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_pow]

theorem padicValNat_prime_pow' {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p (p ^ n) = n := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_prime_pow (p := p) n

theorem padicValNat_self' {p : ℕ} [Fact p.Prime] : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.Prime.multiplicity_self

end CFSG
