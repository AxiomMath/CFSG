module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.MinimalAxioms`

Lemmas about notions from `Mathlib.Algebra.Field.MinimalAxioms` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem entries_of_sq_eq_one {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (a b c d : F)
    (h00 : a * a + b * c = 1) (h01 : a * b + b * d = 0) (h10 : c * a + d * c = 0)
    (hdet : a * d - b * c = 1) : b = 0 ∧ c = 0 ∧ d = a ∧ (a = 1 ∨ a = -1) := by
  by_cases had : a + d = 0
  · exfalso
    apply h2
    have hd : d = -a := by linear_combination had
    rw [hd] at hdet
    linear_combination (-1 : F) * h00 + (-1 : F) * hdet
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination h01
      exact (mul_eq_zero.1 this).resolve_right had
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination h10
      exact (mul_eq_zero.1 this).resolve_right had
    subst hb hc
    have ha : a * a = 1 := by linear_combination h00
    have hda : a * d = 1 := by linear_combination hdet
    have hd : d = a := by
      have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
      apply mul_left_cancel₀ ha0
      rw [hda, ha]
    exact ⟨rfl, rfl, hd, mul_self_eq_one_iff.1 ha⟩

theorem three_term_quadratic_ratio {field : Type*} [Field field]
    (leftDegree rightDegree sumDegree leftValue rightValue sumValue : field)
    (hleft : leftDegree ≠ 0) (hright : rightDegree ≠ 0) (hsum : sumDegree ≠ 0)
    (hdegrees : sumDegree = -leftDegree - rightDegree)
    (hvalues : sumValue = leftValue + rightValue)
    (hquadratic : leftValue ^ 2 / leftDegree + rightValue ^ 2 / rightDegree +
      sumValue ^ 2 / sumDegree = 0) :
    leftValue / leftDegree = rightValue / rightDegree := by
  have hcombined : (leftValue * rightDegree - rightValue * leftDegree) ^ 2 = 0 := by
    rw [hdegrees, hvalues] at hquadratic
    have hdenominator : -leftDegree - rightDegree ≠ 0 := by rw [← hdegrees]; exact hsum
    field_simp [hleft, hright, hdenominator] at hquadratic
    linear_combination -hquadratic
  have hcross : leftValue * rightDegree = rightValue * leftDegree := by
    apply sub_eq_zero.mp
    exact (pow_eq_zero_iff (by omega : (2 : ℕ) ≠ 0)).mp hcombined
  exact (div_eq_div_iff hleft hright).mpr hcross

section

open Matrix
variable {K : Type} [Field K]

theorem pow_eq_self_of_sq_neg_one {q : ℕ} (hq : q % 4 = 1) {a : K} (ha : a * a = -1) : a ^ q = a := by
  obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
  have h4 : a ^ 4 = 1 := by
    have : a ^ 4 = (a * a) * (a * a) := by ring
    rw [this, ha]; norm_num
  rw [hk, pow_succ, pow_mul, h4, one_pow, one_mul]

theorem prod_sign {t : Fin 4 → K} (ht : ∀ i, t i = 1 ∨ t i = -1) :
    t 0 * t 1 * t 2 * t 3 = 1 ∨ t 0 * t 1 * t 2 * t 3 = -1 := by
  rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2 <;>
    rcases ht 3 with h3 | h3 <;> simp [h0, h1, h2, h3]

end

section

open Matrix Subgroup
variable {K : Type} [Field K]

theorem pm_mul {a b : K} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem sq_sign {a : K} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> simp

end

section

open scoped Classical
variable {F : Type} [Field F]

theorem neg_one_ne_one_of_two (h2 : (2 : F) ≠ 0) : (-1 : F) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h

end

section

open scoped Matrix
variable {K : Type} [Field K]

theorem burnsideB4h_neg_one_eq (hK : ∀ s : K, s = 0 ∨ s = 1) : (-1 : K) = 1 := by
  rcases hK (-1) with h | h
  · exact absurd (neg_eq_zero.1 h) one_ne_zero
  · exact h

end

section

open scoped Pointwise commutatorElement
variable {K : Type} [Field K]

theorem sixTorus_neg_eq (h2 : (2 : K) = 0) (c : K) : -c = c := by
  rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]

end

section

open scoped commutatorElement
variable {F : Type} [Field F] {G : Type*} [Group G]

theorem map_neg_of_add {f : F → G} (hf : ∀ s t, f (s + t) = f s * f t) (s : F) :
    f (-s) = (f s)⁻¹ := by
  have h0 : f 0 = 1 := by
    have h := hf 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h.symm
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hf, neg_add_cancel, h0]

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

omit [Field K] in
theorem neg_one_eq_one_of_two [Field K] (h2 : (2 : K) = 0) : (-1 : K) = 1 := by
  rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]

end

section

open scoped commutatorElement
variable {k : Type} [Field k]

theorem sign_cases {ε : k} (h : ε * ε = 1) : ε = 1 ∨ ε = -1 := mul_self_eq_one_iff.1 h

end

section

variable {F : Type} [Field F]

theorem sq_eq_one_iff_pm {a : F} : a * a = 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have : (a - 1) * (a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  · rintro (rfl | rfl) <;> ring

theorem zero_of_eq_neg (h2 : (2 : F) ≠ 0) {a : F} (h : a = -a) : a = 0 :=
  (mul_eq_zero.mp (show (2 : F) * a = 0 by linear_combination h)).resolve_left h2

end

section

variable {K : Type} [Field K]

theorem eq_neg_one_of_mul_self {μ : K} (hμ : μ * μ = 1) (h1 : μ ≠ 1) : μ = -1 := by
  have h : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact eq_neg_of_add_eq_zero_left h

end

section

theorem k328dr_neg_one_ne_one' {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (-1 : K) ≠ 1 := by
  intro h
  apply h2
  rw [show (2 : K) = 1 - (-1) by ring, h, sub_self]

theorem one_ne_neg_one_of_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (1 : K) ≠ -1 := by
  intro h
  apply h2
  have h1 : (1 : K) - -1 = 0 := sub_eq_zero.mpr h
  have h2' : (1 : K) - -1 = 2 := by ring
  rw [h2'] at h1
  exact h1

theorem s4_eq_zero_of_neg_eq_self {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {x : F} (h : -x = x) : x = 0 := by
  have h' : x + x = 0 := by linear_combination -h
  have h2x : (2 : F) * x = 0 := by rw [two_mul]; exact h'
  exact (mul_eq_zero.mp h2x).resolve_left h2

section

open Matrix Subgroup
variable {K : Type} [Field K]

lemma k330c_om5 {ω : K} (h2 : ω ^ 2 = -1 - ω) (h3 : ω ^ 3 = 1) :
    ω ^ 5 = -1 - ω := by
  rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, h3, one_mul, h2]

end

section

open Module
variable {K : Type*} [Field K]

theorem one_ne_neg_one_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (1 : K) ≠ -1 := by
  intro h
  apply h2
  calc (2 : K) = 1 - -1 := by ring
    _ = 0 := by rw [← h, sub_self]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {L : Type*} [Field L]

theorem family_zero {X : L → G} (h : ∀ c d, X (c + d) = X c * X d) : X 0 = 1 := by
  have h2 : X 0 * X 0 = X 0 * 1 := by rw [mul_one, ← h, add_zero]
  exact mul_left_cancel h2

end

section

open scoped commutatorElement Pointwise
variable {K : Type*} {E : Type*} [Field K] [Group E]

theorem eq_one_of_map_add_of_map_mul {c : K → E} (hadd : ∀ a b, c (a + b) = c a * c b)
    {r : K} (hr : r ≠ 1) (hinv : ∀ a, c (r * a) = c a) (a : K) : c a = 1 := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h := hinv ((r - 1)⁻¹ * a)
  rw [show r * ((r - 1)⁻¹ * a) = a + (r - 1)⁻¹ * a by field_simp; ring, hadd] at h
  exact mul_eq_right.mp h

end

section

variable {F : Type} [Field F] {b : F} {c : F}

theorem h0_algebra (h2 : (2 : F) ≠ 0) {a b c d : F}
    (R1 : a * b = 0) (R3 : a * d + b * c = 1) (R4 : a * a + b * c = 1)
    (R5 : a * b + b * d = 0) (R6 : c * a + d * c = 0) :
    (b = 0 ∧ c = 0 ∧ d = a ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ d = 0 ∧ b ≠ 0 ∧ b * c = 1) := by
  by_cases hb : b = 0
  · left
    subst hb
    have h4 : a * a = 1 := by simpa using R4
    have ha0 : a ≠ 0 := fun h => by rw [h] at h4; simp at h4
    have hd : d = a := by
      have h3 : a * d = 1 := by simpa using R3
      have : a * d = a * a := h3.trans h4.symm
      exact mul_left_cancel₀ ha0 this
    have hc : c = 0 := by
      have : c * (2 * a) = 0 := by rw [hd] at R6; linear_combination R6
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (mul_ne_zero h2 ha0)
    refine ⟨rfl, hc, hd, ?_⟩
    have : (a - 1) * (a + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · right
    have ha : a = 0 := (mul_eq_zero.mp R1).resolve_right hb
    subst ha
    have hd : d = 0 := by
      have : b * d = 0 := by simpa using R5
      exact (mul_eq_zero.mp this).resolve_left hb
    subst hd
    exact ⟨rfl, rfl, hb, by simpa using R3⟩

end

end

end CFSG
