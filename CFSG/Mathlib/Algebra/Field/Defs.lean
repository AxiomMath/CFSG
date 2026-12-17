module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.Defs`

Lemmas about notions from `Mathlib.Algebra.Field.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_of_cube_eq_one {F : Type} [Field F] {μ ν : F} (hμ3 : μ ^ 3 = 1) (hμ1 : μ ≠ 1)
    (hν3 : ν ^ 3 = 1) : ν = 1 ∨ ν = μ ∨ ν = μ ^ 2 := by
  have hs : μ ^ 2 + μ + 1 = 0 := by
    have h : (μ - 1) * (μ ^ 2 + μ + 1) = 0 := by linear_combination hμ3
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hμ1)
  have h : (ν - 1) * ((ν - μ) * (ν - μ ^ 2)) = 0 := by
    linear_combination hν3 + (-ν ^ 2 + ν) * hs + (ν - 1) * hμ3
  rcases mul_eq_zero.1 h with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h2))

theorem eq_one_of_mul_self_eq_one_char_two {E : Type*} [Field E] (h2 : (2 : E) = 0) {a : E}
    (ha : a * a = 1) : a = 1 := by
  have h1 : (a - 1) * (a - 1) = 0 := by linear_combination ha + (1 - a) * h2
  exact sub_eq_zero.1 (mul_self_eq_zero.1 h1)

theorem eq_one_or_of_cube {K : Type*} [Field K] {ω : K} (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {z : K} (hz : z ^ 3 = 1) : z = 1 ∨ z = ω ∨ z = ω ^ 2 := by
  have h1 : 1 + ω + ω ^ 2 = 0 := by
    have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hω1)
  have hp : (z - 1) * (z - ω) * (z - ω ^ 2) = 0 := by
    linear_combination hz + (z - z ^ 2) * h1 + (z - 1) * hω
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

theorem eq_tau_or_sq {K : Type} [Field K] {ζ t : K} (hζ3 : ζ ^ 3 = 1) (hζ : ζ ≠ 1)
    (ht3 : t ^ 3 = 1) (ht : t ≠ 1) : t = ζ ∨ t = ζ ^ 2 := by
  have h1 : ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hζ
    · exact h
  have h2 : t ^ 2 + t + 1 = 0 := by
    have : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination ht3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) ht
    · exact h
  have : (t - ζ) * (t - ζ ^ 2) = 0 := by linear_combination h2 - t * h1 + hζ3
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem eq_zero_of_eq_mul_self_of_ne_one {K : Type} [Field K] {Y c : K} (hc : c ≠ 1) (e : Y = c * Y) : Y = 0 := by
  have : (1 - c) * Y = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hc
  · exact h

theorem int_unit_ne_zero {F : Type} [Field F] {N : ℤ} (h : N = 1 ∨ N = -1) : (N : F) ≠ 0 := by
  rcases h with h | h <;> rw [h] <;> simp

theorem l154_sq_eq_one_char_two {F : Type} [Field F] (h2 : (2 : F) = 0) {c : F} (hc : c ^ 2 = 1) : c = 1 := by
  have h : (c - 1) ^ 2 = 0 := by linear_combination hc + (1 - c) * h2
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)

theorem tau_facts {F : Type} [Field F] {τ : F} (hτ3 : τ ^ 3 = 1) (hτ1 : τ ≠ 1) :
    τ ≠ 0 ∧ τ ^ 2 ≠ 1 ∧ τ ≠ τ ^ 2 := by
  have hτ0 : τ ≠ 0 := fun h0 => by rw [h0] at hτ3; norm_num at hτ3
  refine ⟨hτ0, fun h2 => ?_, fun h2 => ?_⟩
  · have h3 : τ ^ 3 = τ := by
      calc τ ^ 3 = τ ^ 2 * τ := by ring
        _ = τ := by rw [h2, one_mul]
    exact hτ1 (h3.symm.trans hτ3)
  · have h3 : τ * (1 - τ) = 0 := by linear_combination h2
    exact hτ1 (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hτ0)).symm

theorem two_ne_zero_of_three {F : Type} [Field F] (h3 : (3 : F) = 0) : (2 : F) ≠ 0 :=
  fun h => one_ne_zero (by linear_combination h3 - h)

section

open Matrix
variable {F : Type} [Field F]

theorem cube_root_relation {ω : F} (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) : ω ^ 2 + ω + 1 = 0 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) hω1
  · exact h

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem exists_scalar {s t s' t' : F} (hd : s ≠ 0 ∨ t ≠ 0) (hd' : s' ≠ 0 ∨ t' ≠ 0)
    (h0 : s * t' - t * s' = 0) : ∃ l : F, l ≠ 0 ∧ s = l * s' ∧ t = l * t' := by
  by_cases hs' : s' = 0
  · have ht' : t' ≠ 0 := hd'.resolve_left (not_not.mpr hs')
    subst hs'
    have hs : s = 0 := by
      have : s * t' = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_right ht'
    refine ⟨t / t', ?_, by simp [hs], by field_simp⟩
    intro hl
    rw [div_eq_zero_iff] at hl
    rcases hl with hl | hl
    · rcases hd with hd | hd
      · exact hd hs
      · exact hd hl
    · exact ht' hl
  · refine ⟨s / s', ?_, by field_simp, ?_⟩
    · intro hl
      rw [div_eq_zero_iff] at hl
      rcases hl with hl | hl
      · have ht : t = 0 := by
          have : t * s' = 0 := by linear_combination -h0 + t' * hl
          exact (mul_eq_zero.mp this).resolve_right hs'
        rcases hd with hd | hd
        · exact hd hl
        · exact hd ht
      · exact hs' hl
    · field_simp
      linear_combination -h0

end

section

open Matrix
variable {F : Type} [Field F] {ω : F} (hω3 : ω ^ 3 = 1)

include hω3 in
theorem ω_ne_zero : ω ≠ 0 := by
  rintro rfl
  norm_num at hω3

end

section

open Matrix
variable {K : Type*} [Field K]

theorem sq_ne_one_of_cube {ω : K} (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) : ω ^ 2 ≠ 1 := by
  intro h2
  apply hω1
  rw [pow_succ, h2, one_mul] at hω
  exact hω

end

section

open Matrix
variable {K : Type*} [Field K] {ω : K}

theorem one_add_add_sq_eq_zero (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hω1)

end

section

open Matrix
variable {K : Type} [Field K]

theorem kds_quad {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) : ω ^ 2 + ω + 1 = 0 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hω1)

theorem pow_eq_self_of_cube {c : K} (hc : c ^ 3 = 1) {r : ℕ} (hr : r % 3 = 1) : c ^ r = c := by
  rw [pow_eq_pow_mod r hc, hr, pow_one]

theorem uqf_rel {s g d : K} (hg : g ≠ 0) (h : s * g * d = g) : s * d = 1 := by
  apply mul_right_cancel₀ hg
  linear_combination h

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] {ω : K} (hω : ω ^ 2 + ω + 1 = 0)

omit [CharP K 2] in
include hω in
theorem omega_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω

end

section

open Matrix
variable {K : Type} [Field K] {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)

end

section

open Matrix
variable {K : Type} [Field K] {ω : K}

theorem root_ne_zero (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  rintro rfl
  norm_num at hω

end

section

open Module
variable {K : Type*} [Field K] {ω : K}

theorem one_add_omega_add_sq (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hω1
  · exact h1

end

section

open Module Polynomial
variable {K : Type*} [Field K] {ω : K}

theorem cube_eq_one_of_sq_add (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

end

section

open scoped Classical
variable {L : Type} [Field L]

theorem pow_two_pow_two_of_pow_three {u : L} (hu : u ^ 3 = 1) : (u ^ 2) ^ 2 = u := by
  calc (u ^ 2) ^ 2 = u * u ^ 3 := by ring
    _ = u := by rw [hu, mul_one]

theorem sq_ne_one_of {u : L} (hu3 : u ^ 3 = 1) (hu : u ≠ 1) : u ^ 2 ≠ 1 := by
  intro h
  apply hu
  linear_combination (-u) * hu3 + (u ^ 2 + 1) * h

end

section

open scoped Pointwise IsMulCommutative
variable {F : Type} [Field F]

theorem add_self_eq (h2 : (2 : F) = 0) (a : F) : a + a = 0 := by
  rw [← two_mul, h2, zero_mul]

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [Finite F] [CharP F 2]

end

section

open scoped commutatorElement
variable {K : Type} [Field K] (h2 : (2 : K) = 0)

include h2 in
theorem eq_one_of_sq {a : K} (h : a * a = 1) : a = 1 := by
  have h1 : (a - 1) ^ 2 = 0 := by linear_combination h + (1 - a) * h2
  have h3 := (pow_eq_zero_iff two_ne_zero).1 h1
  linear_combination h3

end

section

open scoped commutatorElement
variable {K : Type} [Field K] {b : K} {c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)

include hirr in
theorem ne_zero_of_irr' : c ≠ 0 := by simpa using hirr 0

end

section

variable {F : Type} [Field F]

theorem pow_cube_root {ω : F} (hω3 : ω ^ 3 = 1) (q : ℕ) : ω ^ q = ω ^ (q % 3) := by
  conv_lhs => rw [← Nat.div_add_mod q 3, pow_add, pow_mul, hω3, one_pow, one_mul]

end

section

variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem root_cases {ω y : F} (hω : ω ^ 2 + ω + 1 = 0) (hy : y ^ 2 + y + 1 = 0) :
    y = ω ∨ y = ω ^ 2 := by
  have : (y - ω) * (y - ω ^ 2) = 0 := by linear_combination hy + (ω - 1 - y) * hω
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

end

section

variable {K : Type*} [Field K]

theorem four_ne_zero_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

end

section

variable {K : Type} [Field K]

theorem eq_zero_of_mul_eq_mul {x a b : K} (hne : a ≠ b) (h : x * a = b * x) : x = 0 := by
  have : x * (a - b) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)

theorem four_ne_zero_of (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2] {b : K} {c : K}

omit [Finite K] [CharP K 2] in
theorem binary_eq_zero (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {s t : K}
    (h : s ^ 2 + b * s * t + c * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    apply hirr (s / t)
    field_simp
    linear_combination h

end

section

theorem configC_solve2 {K : Type} [Field K] {X Y a0 a1 b0 b1 : K}
    (h1 : X * a0 + Y * a1 = 0) (h2 : X * b0 + Y * b1 = 0) (hdet : a0 * b1 - a1 * b0 ≠ 0) :
    X = 0 ∧ Y = 0 := by
  have hX : X * (a0 * b1 - a1 * b0) = 0 := by linear_combination b1 * h1 - a1 * h2
  have hY : Y * (a0 * b1 - a1 * b0) = 0 := by linear_combination -b0 * h1 + a0 * h2
  exact ⟨(mul_eq_zero.mp hX).resolve_right hdet, (mul_eq_zero.mp hY).resolve_right hdet⟩

theorem eq_zero_of_norm_form {K : Type*} [Field K] (hroot : ∀ x : K, x ^ 2 + x + 1 ≠ 0) {α β : K}
    (h : α ^ 2 - α * β + β ^ 2 = 0) : α = 0 ∧ β = 0 := by
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨?_, rfl⟩
    simpa using h
  · exfalso
    refine hroot (-(α / β)) ?_
    field_simp
    linear_combination h

theorem fd_eq_one_of_sq_cube {L : Type} [Field L] {z : L} (h2 : z ^ 2 = 1)
    (h3 : z ^ 3 = 1) : z = 1 := by
  have h : z ^ 3 = z ^ 2 * z := by ring
  rw [h2, one_mul, h3] at h
  exact h.symm

lemma frame_three_ne_zero {F : Type*} [Field F] {ω : F} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : (3 : F) ≠ 0 := by
  have hsum : (1 : F) + ω + ω ^ 2 = 0 := by
    have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      rw [show (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 by ring, hω3, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hω1)
  intro h30
  have hsq : (ω - 1) ^ 2 = 0 := by
    rw [show (ω - 1) ^ 2 = (1 + ω + ω ^ 2) - 3 * ω by ring, hsum, h30]
    ring
  exact hω1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

lemma k328r6f_omega_cube (F : Type) [Field F] (ω : F)
    (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

lemma sign_mul_cancel {k : Type*} [Field k] {sa sa' lam i : k}
    (hsa : sa * sa = 1) (hsa' : sa' * sa' = 1) :
    sa' * (sa * (lam * (sa * sa')) * i) = lam * i := by
  have hκ : sa * sa' * (sa * sa') = 1 := by
    calc sa * sa' * (sa * sa') = sa * sa * (sa' * sa') := by ring
      _ = 1 := by rw [hsa, hsa', mul_one]
  calc sa' * (sa * (lam * (sa * sa')) * i)
      = sa' * sa * (sa * sa') * lam * i := by ring
    _ = sa * sa' * (sa * sa') * lam * i := by rw [mul_comm sa' sa]
    _ = lam * i := by rw [hκ, one_mul]

lemma triD4Line_omega_sq_cube_eq_one (F : Type) [Field F] (ω : F) (hω3 : ω ^ 3 = 1) :
    (ω ^ 2) ^ 3 = 1 := by
  calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hω3, one_pow]

section

open Matrix
variable {F : Type} [Field F]

theorem sl3Diag_ne_zero {w : Fin 3 → F} (hw : w 0 * w 1 * w 2 = 1) (i : Fin 3) : w i ≠ 0 := by
  intro h0
  fin_cases i <;> simp_all

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem cube_pow_eq_one {ω : F} (hω3 : ω ^ 3 = 1) (j : ℕ) : (ω ^ j) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]

end

section

open Matrix
variable {K : Type*} [Field K]

lemma one_add_one_of_two (h2 : ∀ a : K, a = 0 ∨ a = 1) : (1 : K) + 1 = 0 := by
  rcases h2 ((1 : K) + 1) with h | h
  · exact h
  · exact absurd (add_left_cancel (a := (1 : K)) (b := 1) (c := 0) (by simp at h)) one_ne_zero

end

section

open Matrix
variable {K : Type*} [Field K] {ω : K}

end

section

open Matrix
variable {K : Type} [Field K]

theorem sq_pow_three {τ : K} (hτ : τ ^ 3 = 1) : (τ ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hτ, one_pow]

end

section

open Matrix Subgroup
variable {K : Type} [Field K]

lemma k330c_om4 {ω : K} (h3 : ω ^ 3 = 1) : ω ^ 4 = ω := by
  rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, h3, one_mul, pow_one]

lemma k330c_om6 {ω : K} (h3 : ω ^ 3 = 1) : ω ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add, h3, mul_one]

end

section

open Module Polynomial LinearMap
variable {K : Type*} [Field K]

end

section

open Subgroup
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem eq_zero_of_eq_mul_of_ne_one {c y : F} (hc : c ≠ 1) (hy : y = c * y) : y = 0 := by
  have h : (c - 1) * y = 0 := by rw [sub_mul, one_mul, ← hy, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hc)

end

section

open scoped Matrix
variable {K : Type} [Field K]

theorem sq_root_omega {ω : K} (h : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  linear_combination (ω ^ 2 - ω + 1) * h

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {L : Type*} [Field L]

theorem commute_x {X : L → G} (h : ∀ c d, X (c + d) = X c * X d) (c d : L) :
    X c * X d = X d * X c := by
  rw [← h, ← h, add_comm]

end

section

variable {K : Type} [Field K]

theorem cube_roots_eq {μ x : K} (hμ : μ ^ 2 + μ + 1 = 0) (hx : x ^ 3 = 1) :
    x = 1 ∨ x = μ ∨ x = μ ^ 2 := by
  have h : (x - 1) * (x - μ) * (x - μ ^ 2) = 0 := by
    linear_combination hx + (-x ^ 2 + μ * x - μ + 1) * hμ
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

end

section

variable {K : Type} [Field K] [CharP K 2] {ω : K}

omit [CharP K 2] in
lemma gam3_w_ne_zero (hω : ω * ω = ω + 1) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  simp at hω

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem eq_zero_or_one_of_sq {x : K} (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have hx : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr (sub_eq_zero.mp h')

end

end

end CFSG

end

namespace CFSG.StandardType.L613C3
open scoped Matrix
variable {K : Type} [Field K] [CharP K 2] {ω : K}

omit [CharP K 2] in
public theorem omega_sq_cube (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, omega_cube hω, one_pow]

end CFSG.StandardType.L613C3
