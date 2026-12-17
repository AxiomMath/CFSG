module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.Algebra.EuclideanDomain.Field`

Lemmas about notions from `Mathlib.Algebra.EuclideanDomain.Field` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cube_root_cases {K : Type} [Field K] {ω x : Kˣ} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) (hx : x ^ 3 = 1) : x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  have hW3 : (ω : K) ^ 3 = 1 := by
    have := congrArg Units.val hω3
    simpa using this
  have hW1 : (ω : K) ≠ 1 := fun h => hω1 (Units.ext h)
  have hX3 : (x : K) ^ 3 = 1 := by
    have := congrArg Units.val hx
    simpa using this
  have hsum : 1 + (ω : K) + (ω : K) ^ 2 = 0 := by
    have h : ((ω : K) - 1) * (1 + (ω : K) + (ω : K) ^ 2) = 0 := by linear_combination hW3
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hW1
    · exact h
  have hprod : ((x : K) - 1) * ((x : K) - ω) * ((x : K) - (ω : K) ^ 2) = 0 := by
    linear_combination hX3 + ((x : K) - (x : K) ^ 2) * hsum + ((x : K) - 1) * hW3
  rcases mul_eq_zero.1 hprod with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (Units.ext (sub_eq_zero.1 h))
    · exact Or.inr (Or.inl (Units.ext (sub_eq_zero.1 h)))
  · exact Or.inr (Or.inr (Units.ext (by simpa using sub_eq_zero.1 h)))

theorem kd147c_unit_eq_or_inv {L : Type} [Field L] {A B : Lˣ} (hA3 : A ^ 3 = 1) (hA1 : A ≠ 1)
    (hB3 : B ^ 3 = 1) (hB1 : B ≠ 1) : B = A ∨ B = A⁻¹ := by
  have cube : ∀ C : Lˣ, C ^ 3 = 1 → (C : L) ^ 3 = 1 := fun C hC => by
    have := congrArg Units.val hC
    simpa using this
  have key : ∀ C : Lˣ, C ^ 3 = 1 → C ≠ 1 → (C : L) ^ 2 + C + 1 = 0 := by
    intro C hC3 hC1
    have h3 := cube C hC3
    have h : ((C : L) - 1) * ((C : L) ^ 2 + C + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (Units.ext (by simpa [sub_eq_zero] using h)) hC1
    · exact h
  have hA := key A hA3 hA1
  have hB := key B hB3 hB1
  have h3A := cube A hA3
  have hAinv : A⁻¹ = A ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hA3)
  have hprod : ((B : L) - A) * ((B : L) - A ^ 2) = 0 := by
    linear_combination hB - (B : L) * hA + h3A
  rcases mul_eq_zero.1 hprod with h | h
  · exact Or.inl (Units.ext (sub_eq_zero.1 h))
  · right
    rw [hAinv]
    exact Units.ext (by simpa using sub_eq_zero.1 h)

theorem sq_add_add_one_eq_zero {L : Type} [Field L] {x : Lˣ} (h3 : x ^ 3 = 1) (h1 : x ≠ 1) :
    (x : L) ^ 2 + x + 1 = 0 := by
  have h : ((x : L) - 1) * ((x : L) ^ 2 + x + 1) = 0 := by
    have : (x : L) ^ 3 = 1 := by simpa using congrArg (fun u : Lˣ => (u : L)) h3
    linear_combination this
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.1 h)) h1
  · exact h

open Subgroup in
theorem units_eq_zero {K : Type} [Field K] {c : Kˣ} (hc : c ≠ 1) {X : K}
    (h : (c : K) * X = X) : X = 0 := by
  have hc' : (c : K) - 1 ≠ 0 := fun h0 => hc (Units.ext (by simpa [sub_eq_zero] using h0))
  have : ((c : K) - 1) * X = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hc'

section

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem inv_ne_one' {c : F} (hc1 : c ≠ 1) : c⁻¹ ≠ 1 := fun h => hc1 (inv_eq_one.mp h)

end

section

open Matrix
variable {K : Type} [Field K] {c : Kˣ} (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1)

include hc3 hc1 in
lemma e6Cen_three_ne_zero : (3 : K) ≠ 0 := by
  intro h3
  have h : ((c : K) - 1) ^ 3 = 0 := by
    have hc : (c : K) ^ 3 = 1 := by simpa using congrArg Units.val hc3
    linear_combination hc - (c : K) * ((c : K) - 1) * h3
  have : (c : K) = 1 :=
    sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0)).mp h)
  exact hc1 (Units.ext this)

end

section

open Matrix
variable {k : Type*} [Field k] {u : kˣ}

theorem val_ne_one (hu : u ≠ 1) : (u : k) ≠ 1 := fun h => hu (Units.ext h)

end

section

open Subgroup
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem zeta_sq_ne_one_of_cube {ζ : Kˣ} (h1 : ζ ≠ 1) (h3 : ζ ^ 3 = 1) : ζ ^ 2 ≠ 1 := by
  intro h
  apply h1
  have h4 : ζ ^ 3 = ζ ^ 2 * ζ := pow_succ ζ 2
  rw [h3, h, one_mul] at h4
  exact h4.symm

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem units_ne_of_sq_ne_one {c : Fˣ} (hc : c ^ 2 ≠ 1) :
    (c : F) ≠ 1 ∧ (((c⁻¹ : Fˣ) : F)) ≠ 1 ∧ (c : F) ≠ ((c⁻¹ : Fˣ) : F) := by
  refine ⟨fun h => hc ?_, fun h => hc ?_, fun h => hc ?_⟩
  · rw [Units.val_eq_one.1 h, one_pow]
  · rw [inv_eq_one.1 (Units.val_eq_one.1 h), one_pow]
  · have h' : c = c⁻¹ := Units.val_injective h
    rw [sq, ← mul_inv_cancel c, ← h']

end

section

variable {K : Type} [Field K]

theorem eq_of_sq_eq_of_pow_five {u v : Kˣ} (hu : u ^ 5 = 1) (hv : v ^ 5 = 1)
    (h : u * u = v * v) : u = v := by
  have h6 : ∀ w : Kˣ, w ^ 5 = 1 → w = (w * w) ^ 3 := fun w hw => by
    calc w = w ^ 5 * w := by rw [hw, one_mul]
      _ = (w * w) ^ 3 := by rw [← sq, ← pow_mul, ← pow_succ]
  calc u = (u * u) ^ 3 := h6 u hu
    _ = (v * v) ^ 3 := by rw [h]
    _ = v := (h6 v hv).symm

lemma inv_eq_neg_of_sq_eq_neg_one {t : K} (ht : t ^ 2 = -1) : t⁻¹ = -t := by
  have h : t * (-t) = 1 := by rw [mul_neg, ← pow_two, ht, neg_neg]
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem isUnit_of_natAbs_eq_one {z : ℤ} (h : z.natAbs = 1) : IsUnit (z : K) := by
  rcases Int.natAbs_eq_iff.1 h with rfl | rfl
  · simp
  · simp

end

end

end CFSG
