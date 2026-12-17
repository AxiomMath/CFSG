module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.CharP.CharAndCard

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.Action.ConjAct`

Lemmas about notions from `Mathlib.Algebra.Field.Action.ConjAct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type} [Field F] [Fintype F]

theorem pow_three_eq_one (hF : Fintype.card F = 4) {c : F} (hc : c ≠ 0) : c ^ 3 = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one c hc
  rwa [hF] at this

end

section

open scoped Matrix
variable {F : Type} [Field F] [Fintype F]

theorem two_eq_zero_of_card_eq_four (hF : Fintype.card F = 4) : (2 : F) = 0 := by
  have h := Nat.cast_card_eq_zero F
  rw [hF] at h
  have h4 : (2 : F) * 2 = 0 := by norm_num at h ⊢; exact h
  exact mul_self_eq_zero.1 h4

end

section

open scoped MatrixGroups Matrix
variable {F : Type} [Field F] [CharP F 2] [Fintype F]

omit [CharP F 2] in
theorem exists_ne_zero_ne_one (hF : Fintype.card F = 4) : ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun c _ => by
    by_cases hc : c = 0
    · simp [hc]
    · simp [h c hc]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_univ, hF] at h2
  have h3 := Finset.card_le_two (a := (0 : F)) (b := 1)
  omega

end

section

variable {F : Type} [Field F]

theorem burnsideB4h_unq_pow_three [Fintype F] (hF : Fintype.card F = 4) (ν : Fˣ) : ν ^ 3 = 1 := by
  have h := pow_card_eq_one' (G := Fˣ) (x := ν)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hF] at h
  simpa using h

end

section

variable {K : Type*} [Field K]

theorem exists_sq_add_sq' [Fintype K] (hK : Fintype.card K % 2 = 1) (x : K) :
    ∃ a c : K, a ^ 2 + c ^ 2 = x := by
  obtain ⟨a, c, h⟩ := FiniteField.exists_root_sum_quadratic (R := K)
    (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C x)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by norm_num) x) hK
  refine ⟨a, c, ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at h
  linear_combination h

end

section

universe u

theorem exists_norm_neg_one {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K % 2 = 1) {D : K} (hD : D ≠ 0) : ∃ α β : K, α ^ 2 - D * β ^ 2 = -1 := by
  open Polynomial in
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic (f := X ^ 2 + C 1)
    (g := C (-D) * X ^ 2) (degree_X_pow_add_C two_pos _) (degree_C_mul_X_pow 2 (neg_ne_zero.2 hD))
    hK
  refine ⟨a, b, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X] at h
  linear_combination h

theorem k328r2f_scalars {F : Type} [Field F] [Fintype F] (hF : Fintype.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ ω := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2) (by rw [hF]; norm_num)
  refine ⟨by linear_combination (ω - 1) * hω, fun h => ?_, fun h => ?_⟩
  · have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h] at hω
    exact one_ne_zero (by linear_combination hω - h2 : (1 : F) = 0)
  · have h2 : ω + ω = 0 := CharTwo.add_self_eq_zero ω
    exact one_ne_zero (by linear_combination hω - h - h2 : (1 : F) = 0)

lemma nine3_card_two_eq_one {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K = 2) {x : K} (hx : x ≠ 0) : x = 1 := by
  have h2 : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card]; exact hK
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : K)).mp h2
  exact (huniq x hx).trans (huniq 1 one_ne_zero).symm

lemma uc22s2112r34q35_three_eq_zero {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 3) :
    (3 : F) = 0 := by
  have h := Nat.cast_card_eq_zero (R := F)
  rwa [hF] at h

section

open Polynomial
variable {k : Type u} [Field k]

theorem exists_mul_sq_add_mul_sq_eq [Fintype k] (hk : Fintype.card k % 2 = 1) {b c : k}
    (hb : b ≠ 0) (hc : c ≠ 0) (a : k) : ∃ x y : k, b * x ^ 2 + c * y ^ 2 = a := by
  have hf : degree (C b * X ^ 2) = 2 := degree_C_mul_X_pow 2 hb
  have hg : degree (C c * X ^ 2 - C a) = 2 := by
    rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hc]; norm_num), degree_C_mul_X_pow 2 hc]
    rfl
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic hf hg hk
  refine ⟨x, y, ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub] at h
  linear_combination h

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.WeakClosure81.Orth6Minus

public lemma eq_zero_or_eq_one_or_eq_neg_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 3) (x : F) : x = 0 ∨ x = 1 ∨ x = -1 := by
  classical
  have h3 : (3 : F) = 0 := uc22s2112r34q35_three_eq_zero hF
  have h2 : (2 : F) = -1 := by linear_combination h3
  have h0 : (0 : F) ≠ 1 := zero_ne_one
  have h0' : (0 : F) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.mp h.symm)
  have h1' : (1 : F) ≠ -1 := by
    intro h
    have h2z : (2 : F) = 0 := by linear_combination h
    rw [h2] at h2z
    exact one_ne_zero (neg_eq_zero.mp h2z)
  have hset : ({0, 1, -1} : Finset F) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_triple_eq_three_iff.mpr ⟨h0, h0', h1'⟩, hF]
  have hx : x ∈ ({0, 1, -1} : Finset F) := by
    rw [hset]
    exact Finset.mem_univ x
  simpa using hx

end CFSG.LocalAnalysis.WeakClosure81.Orth6Minus

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r3c_omega_facts {F : Type} [Field F] [Fintype F] (hF : Fintype.card F = 4)
    (ω : F) (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 3 = 1 := by
  have h2 := two_eq_zero_of_card_eq_four (F := F) hF
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, by linear_combination (ω - 1) * hω⟩
  · rw [h] at hω
    exact one_ne_zero (by linear_combination hω)
  · rw [h] at hω
    exact one_ne_zero (by linear_combination hω - h2)
  · exact one_ne_zero (by linear_combination hω - h - ω * h2)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.WeakClosure81.Orth6Minus

public lemma coeff_eq_one_add_sq {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 3)
    {b c : F} (hbc : ∀ s : F, s ^ 2 + b * s + c ≠ 0) : c = 1 + b ^ 2 := by
  have h3 : (3 : F) = 0 := uc22s2112r34q35_three_eq_zero hF
  rcases eq_zero_or_eq_one_or_eq_neg_one hF b with rfl | rfl | rfl <;>
    rcases eq_zero_or_eq_one_or_eq_neg_one hF c with rfl | rfl | rfl
  · exfalso; exact hbc 0 (by norm_num)
  · norm_num
  · exfalso; exact hbc 1 (by norm_num)
  · exfalso; exact hbc 0 (by norm_num)
  · exfalso; exact hbc 1 (by linear_combination h3)
  · linear_combination -h3
  · exfalso; exact hbc 0 (by norm_num)
  · exfalso; exact hbc (-1) (by linear_combination h3)
  · linear_combination -h3

end CFSG.LocalAnalysis.WeakClosure81.Orth6Minus
