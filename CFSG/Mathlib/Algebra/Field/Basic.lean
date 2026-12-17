module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.CharP.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.Basic`

Lemmas about notions from `Mathlib.Algebra.Field.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Matrix
variable {K : Type*} [Field K]

theorem neg_one_ne_one_units_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (-1 : Kˣ) ≠ 1 := by
  intro h
  apply h2
  have := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at this
  linear_combination -this

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem neg_one_units_ne_one (hneg : (-1 : F) ≠ 1) : (-1 : Fˣ) ≠ 1 := fun h =>
  hneg (by simpa using congrArg (fun v : Fˣ => (v : F)) h)

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem eq_of_pow_four {β d : Kˣ} (hβ : β * β = -1) (hd : d ^ 4 = 1) :
    d = 1 ∨ d = -1 ∨ d = β ∨ d = -β := by
  have hβ' : (β : K) * β = -1 := by rw [← Units.val_mul, hβ, Units.val_neg, Units.val_one]
  have hd' : (d : K) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hd, Units.val_one]
  have h0 : ((d : K) - 1) * ((d : K) + 1) * ((d : K) - β) * ((d : K) + β) = 0 := by
    linear_combination hd' + (1 - (d : K) ^ 2) * hβ'
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (Units.ext (by rw [Units.val_one]; linear_combination h))
      · refine Or.inr (Or.inl (Units.ext ?_))
        rw [Units.val_neg, Units.val_one]
        linear_combination h
    · exact Or.inr (Or.inr (Or.inl (Units.ext (by linear_combination h))))
  · exact Or.inr (Or.inr (Or.inr (Units.ext (by rw [Units.val_neg]; linear_combination h))))

end

section

open scoped commutatorElement
variable {K : Type} [Field K] {r : ℕ}

theorem mulSingle_val (m k : Fin r) (s : Kˣ) :
    (((Pi.mulSingle m s : Fin r → Kˣ) k : Kˣ) : K) = if k = m then (s : K) else 1 := by
  rw [Pi.mulSingle_apply]
  split_ifs <;> simp

end

section

variable (K : Type) [Field K]

variable {K} in
theorem ringHom_id_pow_apply (k : ℕ) (c : K) : (RingHom.id K ^ k) c = c := by
  rw [show RingHom.id K = 1 from rfl, one_pow]
  rfl

end

section

variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem sq_eq_one_dichotomy (u : Fˣ) (hu : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have hu' : (u : F) * (u : F) = 1 := by
    have := congrArg Units.val hu
    simpa [sq] using this
  rcases mul_self_eq_one_iff.1 hu' with h | h
  · left
    exact Units.ext (by simpa using h)
  · right
    exact Units.ext (by simpa using h)

omit [Finite F] in
theorem unit_sq_eq_one_iff (x : Fˣ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have h5 : (x : F) * x = 1 := by
      have := congrArg Units.val hx
      simpa [sq] using this
    rcases mul_self_eq_one_iff.mp h5 with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext (by simp [h]))
  · rintro (rfl | rfl)
    · norm_num
    · rw [pow_two]
      apply Units.ext
      simp

end

section

variable {K : Type} [Field K]

theorem neg_one_units_of_two (h2 : (2 : K) = 0) : (-1 : Kˣ) = 1 :=
  Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination -h2)

theorem pgl_units_eq_one_or_neg_one {u : Kˣ} (hu : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h : (u : K) * u = 1 := by rw [← Units.val_mul, ← sq, hu, Units.val_one]
  rcases mul_self_eq_one_iff.1 h with h1 | h1
  · exact Or.inl (Units.ext (by simp [h1]))
  · exact Or.inr (Units.ext (by simp [h1]))

end

section

variable {K : Type} [Field K] {σ : K →+* K}

theorem units_map_map (hσσ : ∀ c, σ (σ c) = c) (y : Kˣ) :
    Units.map σ.toMonoidHom (Units.map σ.toMonoidHom y) = y :=
  Units.ext (hσσ y)

end

section

variable {L : Type} [Field L]

set_option linter.unusedSectionVars false in
theorem map_sign (σ : L →+* L) {η : L} (h : η * η = 1) : σ η = η := by
  have h1 : (η - 1) * (η + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2, map_one]
  · rw [eq_neg_of_add_eq_zero_left h2, map_neg, map_one]

end

section

universe u

section

open scoped Matrix
variable {K : Type*} [Field K]

theorem pm_inv {a : Kˣ} (ha : a = 1 ∨ a = -1) : a⁻¹ = 1 ∨ a⁻¹ = -1 := by
  rcases ha with rfl | rfl <;> simp

end

section

open scoped commutatorElement
variable {F : Type u} [Field F]

theorem eq_one_or_eq_neg_one {y : Fˣ} (h : y * y = 1) : y = 1 ∨ y = -1 := by
  have h' : (y : F) * y = 1 := by rw [← Units.val_mul, h, Units.val_one]
  rcases mul_self_eq_one_iff.mp h' with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by rw [h1, Units.val_neg, Units.val_one]))

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2] {r : ℕ}

omit [CharP K 2] in
theorem mulSingle_mul_apply (a b k : Fin r) (c c' : Kˣ) :
    (((Pi.mulSingle a c * Pi.mulSingle b c' : Fin r → Kˣ) k : Kˣ) : K) =
      (if k = a then (c : K) else 1) * (if k = b then (c' : K) else 1) := by
  rw [Pi.mul_apply, Units.val_mul, Pi.mulSingle_apply, Pi.mulSingle_apply]
  split_ifs <;> simp

end

section

variable {k : Type} [Field k]

theorem neg_one_zpow_sq (n : ℤ) : ((-1 : kˣ) ^ n) ^ 2 = 1 := by
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, one_pow]
  · rw [h.neg_one_zpow]
    simp

end

end

end CFSG

end

namespace CFSG.RankThree.PartOne.N1322
open scoped Matrix
variable {K : Type*} [Field K]

public theorem pm_mul {a b : Kˣ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

end CFSG.RankThree.PartOne.N1322
