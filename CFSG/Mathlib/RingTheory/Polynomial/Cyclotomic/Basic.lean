module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.NeZero
public import Init.Data.Rat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

Lemmas about notions from `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
theorem cyc_of_mul {n : ℕ} (hn : 0 < n) {P : ℤ[X]}
    (hP : P * ∏ d ∈ n.properDivisors, cyclotomic d ℤ = X ^ n - 1) :
    cyclotomic n ℤ = P := by
  have h := prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hrest0 : ∏ d ∈ n.properDivisors, cyclotomic d ℤ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun d _ => cyclotomic_ne_zero d ℤ
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.prod_cons] at h
  exact mul_right_cancel₀ hrest0 (h.trans hP.symm)

open Polynomial in
theorem cyclotomic_five_eq : cyclotomic 5 ℤ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

open Polynomial in
theorem cyclotomic_seven_eq : cyclotomic 7 ℤ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

section

open Polynomial in
theorem cyclotomic_three_eq : cyclotomic 3 ℤ = X ^ 2 + X + 1 := cyclotomic_three ℤ

open Polynomial in
theorem exists_irreducible_dvd_cyclotomic {K : Type} [Field K] {p : ℕ}
    (hp : p.Prime) :
    ∃ g : Polynomial K, Irreducible g ∧ g ∣ Polynomial.cyclotomic p K := by
  have hne : ¬ IsUnit (cyclotomic p K) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero,
      degree_eq_natDegree (cyclotomic_ne_zero p K), natDegree_cyclotomic, Nat.totient_prime hp]
    have := hp.two_le
    norm_cast
    omega
  exact WfDvdMonoid.exists_irreducible_factor hne (cyclotomic_ne_zero p K)

open scoped Matrix in
open Polynomial Polynomial in
lemma ggA5q_d_pos {d : ℕ} (hdeg : (cyclotomic d ℚ).natDegree = 2) : 0 < d := by
  rw [natDegree_cyclotomic] at hdeg
  exact Nat.pos_of_ne_zero fun hd => by subst hd; simp at hdeg

open scoped Matrix in
open Polynomial in
theorem ggB2c_cyclotomic_rootMultiplicity_le_one {p d q : ℕ} (hp : p.Prime)
    (hq : orderOf (q : ZMod p) = d) :
    (cyclotomic d (ZMod p)).rootMultiplicity (q : ZMod p) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Polynomial.cyclotomic_zero, ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
    exact Nat.zero_le 1
  · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
    have hpr : IsPrimitiveRoot (q : ZMod p) d := IsPrimitiveRoot.iff_orderOf.mpr hq
    have hq0 : (q : ZMod p) ≠ 0 := hpr.ne_zero hd
    have hdvd : d ∣ p - 1 := by
      rw [← hq]
      exact ZMod.orderOf_dvd_card_sub_one hq0
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hpd : ¬ p ∣ d := by
      intro h
      have := Nat.le_of_dvd hd0 h
      have := Nat.le_of_dvd hp1 hdvd
      omega
    have hNe : NeZero (d : ZMod p) := ⟨fun h => hpd ((ZMod.natCast_eq_zero_iff d p).1 h)⟩
    have : NeZero (d : ZMod p) := hNe
    have hsep := Polynomial.separable_cyclotomic d (ZMod p)
    have hroot : IsRoot (cyclotomic d (ZMod p)) (q : ZMod p) :=
      Polynomial.isRoot_cyclotomic_iff.mpr hpr
    exact Polynomial.rootMultiplicity_le_one_of_separable hsep (q : ZMod p)

open scoped Pointwise in
open Polynomial in
theorem ggK1Df_dvd_cyclotomic {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {c : K[X]}
    (hc : Irreducible c) (hcm : c.Monic) (hcd : c ∣ X ^ p - 1) (hc1 : c ≠ X - 1) :
    c ∣ cyclotomic p K := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← cyclotomic_prime_mul_X_sub_one K p] at hcd
  rcases hc.prime.dvd_or_dvd hcd with h1 | h1
  · exact h1
  · exfalso
    have heq : c = X - 1 :=
      (eq_of_monic_of_associated hcm (monic_X_sub_C 1)
        (hc.associated_of_dvd (irreducible_X_sub_C 1) h1)).trans (by rw [C_1])
    exact hc1 heq

open scoped Matrix in
open Polynomial in
lemma tc_cyclotomic_four :
    (cyclotomic 4 ℤ : ℤ[X]) = (X : ℤ[X]) ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num,
    Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two]
  simp only [Finset.sum_range_succ, pow_zero, pow_one]
  ring

end

end CFSG
