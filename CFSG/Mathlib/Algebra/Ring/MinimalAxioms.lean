module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Defs
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.MinimalAxioms`

Lemmas about notions from `Mathlib.Algebra.Ring.MinimalAxioms` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mul_comm_of_anticomm {A : Type*} [Ring A] {g x y : A} (hx : g * x = -(x * g))
    (hy : g * y = -(y * g)) : g * (x * y) = x * y * g := by
  rw [← mul_assoc, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

theorem sandwich_eq_zero {A : Type*} [Ring A] {g x : A} (hgx : g * x = -(x * g))
    (hg : g * g = 0) : g * x * g = 0 := by
  rw [hgx, neg_mul, mul_assoc, hg, mul_zero, neg_zero]

section

theorem ggTBJ_refl_aux_inv {R : Type} [CommRing R] (a x v : R) : a - x * v - (-x) * v = a := by
  ring

theorem neg_pow_eq_one_iff_sub {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    (-x) ^ N = 1 ↔ x ^ N - (-1) ^ N = 0 := by
  have hs : ((-1 : R) ^ N) * ((-1 : R) ^ N) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h1 : (-x) ^ N = (-1) ^ N * x ^ N := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [h1, sub_eq_zero]
  constructor
  · intro h
    linear_combination ((-1 : R) ^ N) * h - (x ^ N) * hs
  · intro h
    rw [h]
    exact hs

section

variable {R : Type*} [Ring R]

theorem ring_cycle {a b : R} (ha : a * a = -1) (hb : b * b = -1)
    (hab : a * b = -(b * a)) :
    (1 + a) * (1 + b) * a = b * ((1 + a) * (1 + b)) ∧
      (1 + a) * (1 + b) * b = a * b * ((1 + a) * (1 + b)) := by
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have haba : a * b * a = b := by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, ha, neg_mul, one_mul, neg_neg]
  have hbab : b * a * b = a := by
    rw [hba, neg_mul, mul_assoc, hb, mul_neg, mul_one, neg_neg]
  constructor
  · have e1 : (1 + a) * (1 + b) * a = a + b * a + a * a + a * b * a := by noncomm_ring
    have e2 : b * ((1 + a) * (1 + b)) = b + b * a + b * b + b * a * b := by noncomm_ring
    rw [e1, e2, ha, hb, haba, hbab]
    abel
  · have e1 : (1 + a) * (1 + b) * b = b + b * b + a * b + a * (b * b) := by noncomm_ring
    have e2 : a * b * ((1 + a) * (1 + b)) =
        a * b + a * b * a + a * (b * b) + a * b * a * b := by noncomm_ring
    rw [e1, e2, hb, haba, hb]
    abel

end

end

end CFSG

end

namespace CFSG.RankThree.PartTwo.Census.Spin

public theorem mul_mul_mul_eq_zero_of_anticomm {A : Type*} [Ring A] {g x y : A}
    (hgx : g * x = -(x * g)) (hgy : g * y = -(y * g)) (hg : g * g = 0) : g * x * y * g = 0 := by
  rw [hgx, neg_mul, neg_mul, mul_assoc x g y, mul_assoc x, sandwich_eq_zero hgy hg,
    mul_zero, neg_zero]

end CFSG.RankThree.PartTwo.Census.Spin
