module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Defs`

Lemmas about notions from `Mathlib.Algebra.Ring.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cube_eq_one {R : Type*} [Ring R] (hadd : ∀ x : R, x + x = 0) {a b : R}
    (ha : a * a = 0) (hb : b * b = 0) (haba : a * b * a = a) (hbab : b * a * b = b) :
    ((1 + a) * (1 + b)) ^ 3 = 1 := by
  have hx : (1 + a) * (1 + a) = 1 := by
    rw [show (1 + a) * (1 + a) = 1 + (a + a) + a * a by noncomm_ring, ha, hadd, add_zero,
      add_zero]
  have hy : (1 + b) * (1 + b) = 1 := by
    rw [show (1 + b) * (1 + b) = 1 + (b + b) + b * b by noncomm_ring, hb, hadd, add_zero,
      add_zero]
  have hbr : (1 + a) * (1 + b) * (1 + a) = (1 + b) * (1 + a) * (1 + b) := by
    rw [show (1 + a) * (1 + b) * (1 + a) = 1 + b + a * b + b * a + (a + a) + a * a + a * b * a by
        noncomm_ring,
      show (1 + b) * (1 + a) * (1 + b) = 1 + a + b * a + a * b + (b + b) + b * b + b * a * b by
        noncomm_ring, ha, hb, haba, hbab, hadd, hadd]
    abel
  set x := 1 + a
  set y := 1 + b
  calc (x * y) ^ 3 = x * (y * x * y) * (x * y) := by rw [pow_three]; simp only [mul_assoc]
    _ = x * (x * y * x) * (x * y) := by rw [← hbr]
    _ = (x * x) * y * (x * x) * y := by simp only [mul_assoc]
    _ = 1 := by rw [hx, one_mul, mul_one, hy]

theorem one_add_pow_of_mul_self {R : Type*} [Ring R] {N : R} (hN : N * N = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + n • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hN, smul_zero, add_zero,
      succ_nsmul]
    abel

theorem one_add_pow_of_mul_self_eq_zero {M : Type*} [Ring M] {N : M} (hN : N * N = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + (k : M) * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one,
      mul_assoc, hN, mul_zero, add_zero, add_mul, one_mul]
    abel

theorem suzukiBruhat_entry_23 {R : Type*} [CommRing R] (u τ s : R)
    (hts : τ * s = 1) :
    u = u * τ * s := by
  linear_combination ((-1) * u) * hts

section

variable {R : Type*} [Ring R] {P : R}

theorem kaU4S3_idem_pq (hPP : P * P = P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hPP, sub_self]

theorem kaU4S3_idem_qp (hPP : P * P = P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hPP, sub_self]

theorem one_sub_idempotent (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hPP]; abel

end

section

lemma cc_blk_inv_mul {R : Type} [Ring R] (x xi e : R) (hxi : xi * x = 1)
    (hid : e * e = e) (hc : x * e = e * x) :
    (xi * e + (1 - e)) * (x * e + (1 - e)) = 1 := by
  have hxe : xi * (x * e) = e := by rw [← mul_assoc, hxi, one_mul]
  have hexi : e * (x * e) = x * e := by
    calc e * (x * e) = (e * x) * e := by rw [mul_assoc]
      _ = (x * e) * e := by rw [← hc]
      _ = x * (e * e) := by rw [mul_assoc]
      _ = x * e := by rw [hid]
  have hxe' : (xi * e) * (x * e) = e := by rw [mul_assoc, hexi, hxe]
  noncomm_ring [hxe', hexi, hid]

lemma cc_blk_mul_inv {R : Type} [Ring R] (x xi e : R) (hx : x * xi = 1)
    (hid : e * e = e) (hci : xi * e = e * xi) :
    (x * e + (1 - e)) * (xi * e + (1 - e)) = 1 := by
  have hxe : x * (xi * e) = e := by rw [← mul_assoc, hx, one_mul]
  have hexi : e * (xi * e) = xi * e := by
    calc e * (xi * e) = (e * xi) * e := by rw [mul_assoc]
      _ = (xi * e) * e := by rw [← hci]
      _ = xi * (e * e) := by rw [mul_assoc]
      _ = xi * e := by rw [hid]
  have hxe' : (x * e) * (xi * e) = e := by rw [mul_assoc, hexi, hxe]
  noncomm_ring [hxe', hexi, hid]

lemma cc_inv_comm {R : Type} [Ring R] {x xi e : R} (hx : x * xi = 1)
    (hxi : xi * x = 1) (hc : x * e = e * x) : xi * e = e * xi := by
  calc xi * e = xi * e * (x * xi) := by rw [hx, mul_one]
    _ = xi * (e * x) * xi := by noncomm_ring
    _ = xi * (x * e) * xi := by rw [hc]
    _ = xi * x * e * xi := by noncomm_ring
    _ = e * xi := by rw [hxi]; noncomm_ring

theorem commute_conj_of_commute {R : Type*} [Ring R] {P Q M D T : R} (h1 : P * Q = 1)
    (h2 : Q * P = 1) (hD : Q * M * P = D) (hDT : D * T = T * D) :
    M * (P * T * Q) = (P * T * Q) * M := by
  have hM : M = P * D * Q := by
    rw [← hD]
    calc M = (P * Q) * M * (P * Q) := by rw [h1]; simp
      _ = P * (Q * M * P) * Q := by simp only [mul_assoc]
  have e1 : P * D * Q * (P * T * Q) = P * (D * T) * Q := by
    calc _ = P * D * (Q * P) * T * Q := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]; simp only [mul_assoc]
  have e2 : P * T * Q * (P * D * Q) = P * (T * D) * Q := by
    calc _ = P * T * (Q * P) * D * Q := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [hM, e1, e2, hDT]

theorem ggTBJXAux_add {R : Type} [CommRing R] (a b x y v : R) :
    a + b - (x + y) * v = (a - x * v) + (b - y * v) := by
  ring

theorem ggTBJ_refl_aux_sub_eq_self {R : Type} [CommRing R] {a b : R} (h : a - b = a) : b = 0 := by
  have h' : a + -b = a + 0 := by simpa using h
  exact neg_eq_zero.mp (add_left_cancel h')

theorem ggTBJ_refl_aux_sub_zero {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  ring

theorem k91cf3_two_sub_eq_three {R : Type*} [Ring R] {x : R} (h : 1 + x + x ^ 2 = 0) :
    2 - x - x ^ 2 = 3 := by
  have h1 : (1 : R) + (x + x ^ 2) = 0 := by rwa [← add_assoc]
  rw [sub_sub, eq_neg_of_add_eq_zero_right h1, sub_neg_eq_add, two_add_one_eq_three]

theorem one_add_mul_comm {R : Type*} [Ring R] {x y : R} (h : x * y = y * x) :
    (1 + x) * (1 + y) = (1 + y) * (1 + x) :=
  ((Commute.one_left (1 + y)).add_left ((Commute.one_right x).add_right h)).eq

theorem sign_cast_eq {R : Type*} [CommRing R] {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (s : R) * (s : R) = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma sub_one_mul_sub_one {R : Type*} [Ring R] (h2 : ∀ y : R, y + y = 0) {x : R}
    (hx : x * x = 1) : (x - 1) * (x - 1) = 0 := by
  have e : (x - 1) * (x - 1) = x * x - (x + x) + 1 := by noncomm_ring
  rw [e, hx, h2 x, sub_zero]
  exact h2 1

section

open Module
variable {R : Type*} [CommRing R] {A : R} {B : R}

end

section

open Module
variable {R : Type*} [Ring R]

theorem sq_of_pair (h2 : ∀ x : R, x + x = 0) {φ ψ : R} (hφ : φ * φ = 0)
    (hψ : ψ * ψ = 0) (hφψφ : φ * ψ * φ = 0) (hψφψ : ψ * φ * ψ = 0) :
    (1 + φ) * (1 + ψ) * ((1 + φ) * (1 + ψ)) = 1 + φ * ψ + ψ * φ := by
  have e : (1 + φ) * (1 + ψ) * ((1 + φ) * (1 + ψ)) = 1 + φ * ψ + ψ * φ + (φ + φ) + (ψ + ψ) +
      (φ * ψ + φ * ψ) + φ * φ + ψ * ψ + φ * ψ * φ + ψ * φ * ψ + φ * (ψ * ψ) + φ * φ * ψ +
      φ * ψ * φ * ψ := by noncomm_ring
  rw [e, hφψφ, hψφψ, hφ, hψ, h2, h2, h2]
  simp

theorem sq_sq_of_pair (h2 : ∀ x : R, x + x = 0) {φ ψ : R} (hφ : φ * φ = 0)
    (hψ : ψ * ψ = 0) (hφψφ : φ * ψ * φ = 0) (hψφψ : ψ * φ * ψ = 0) :
    (1 + φ * ψ + ψ * φ) * (1 + φ * ψ + ψ * φ) = 1 := by
  have e : (1 + φ * ψ + ψ * φ) * (1 + φ * ψ + ψ * φ) = 1 + (φ * ψ + φ * ψ) + (ψ * φ + ψ * φ) +
      φ * ψ * φ * ψ + φ * (ψ * ψ) * φ + ψ * (φ * φ) * ψ + ψ * φ * ψ * φ := by noncomm_ring
  rw [e, hφψφ, hψφψ, hφ, hψ, h2, h2]
  simp

end

end

end CFSG
