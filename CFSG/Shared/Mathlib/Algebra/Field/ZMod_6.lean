module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs

namespace CFSG
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
public theorem neg_eq_self' [Module (ZMod 2) V] (x : V) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

end CFSG

namespace CFSG

public theorem vec_eq_of_add_eq_zero {n : ℕ} {u v : Fin n → ZMod 2} (h : u + v = 0) : u = v := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  revert this
  generalize u i = a
  generalize v i = b
  revert a b
  decide

end CFSG

namespace CFSG
open Module
open Submodule
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem mem_span_pair_iff {x y z : V} :
    z ∈ span (ZMod 2) {x, y} ↔ z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have hab : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hab a with rfl | rfl <;> rcases hab b with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

end CFSG

namespace CFSG

public theorem exists_dot_zero_one {n : ℕ} {w₂ w : Fin n → ZMod 2} (hw : w ≠ 0) (hww : w ≠ w₂) :
    ∃ ψ : Fin n → ZMod 2, ψ ⬝ᵥ w₂ = 0 ∧ ψ ⬝ᵥ w = 1 := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  by_cases h : ∃ i, w i = 1 ∧ w₂ i = 0
  · obtain ⟨i, hi, hi'⟩ := h
    exact ⟨Pi.single i 1, by rw [single_one_dotProduct, hi'], by rw [single_one_dotProduct, hi]⟩
  · push Not at h
    obtain ⟨i, hi⟩ : ∃ i, w i = 1 := by
      by_contra h'
      push Not at h'
      exact hw (funext fun i => (h01 (w i)).resolve_right (h' i))
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ w₂ j := by
      by_contra h'
      push Not at h'
      exact hww (funext h')
    have hi' : w₂ i = 1 := (h01 _).resolve_left (h i hi)
    have hj0 : w j = 0 := (h01 _).resolve_right fun h1 =>
      hj (h1.trans ((h01 _).resolve_left (h j h1)).symm)
    have hj1 : w₂ j = 1 := (h01 _).resolve_left fun h2 => hj (hj0.trans h2.symm)
    refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
    · rw [add_dotProduct, single_one_dotProduct, single_one_dotProduct, hi', hj1]
      decide
    · rw [add_dotProduct, single_one_dotProduct, single_one_dotProduct, hi, hj0, add_zero]

end CFSG

namespace CFSG
open scoped Matrix
variable {n : ℕ}

public theorem exists_dotProduct_eq_one_two {a b : Fin n → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : Fin n → ZMod 2, g ⬝ᵥ a = 1 ∧ g ⬝ᵥ b = 1 := by
  classical
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
  by_cases hc : ∃ k, a k = 1 ∧ b k = 1
  · obtain ⟨k, hka, hkb⟩ := hc
    refine ⟨Pi.single k 1, ?_, ?_⟩
    · rw [single_dotProduct, one_mul, hka]
    · rw [single_dotProduct, one_mul, hkb]
  · have hc' : ∀ k, a k = 1 → b k ≠ 1 := fun k h1 h2 => hc ⟨k, h1, h2⟩
    have hai : a i = 1 := hz _ hi
    have hbj : b j = 1 := hz _ hj
    have hbi : b i = 0 := by
      have h1 := hc' i hai
      revert h1
      generalize b i = x
      revert x
      decide
    have haj : a j = 0 := by
      have h1 : a j ≠ 1 := fun h => hc' j h hbj
      revert h1
      generalize a j = x
      revert x
      decide
    refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
    · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, hai, haj]
      decide
    · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, hbi, hbj]
      decide

end CFSG

namespace CFSG

public theorem single_eq_smul {n : ℕ} (i : Fin n) (a : ZMod 3) :
    Pi.single i a = a • (Pi.single i 1 : Fin n → ZMod 3) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

end CFSG
