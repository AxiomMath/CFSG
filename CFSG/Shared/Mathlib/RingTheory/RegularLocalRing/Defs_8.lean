module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG
variable {K : Type} [Field K]

public theorem twThree_ne_zero {ω : K} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) : (3 : K) ≠ 0 := by
  intro h3
  apply hω1
  have h : (ω - 1) ^ 3 = 0 := by linear_combination hω3 + (ω - ω ^ 2) * h3
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)

end CFSG

namespace CFSG.ClassicalInvolution.RouteD.Exotic
open Matrix
variable {F : Type} [Field F]

public theorem exists_vecMulVec_of_det_eq_zero {Z : Matrix (Fin 2) (Fin 2) F} (hZ : Z ≠ 0)
    (hd : Z.det = 0) :
    ∃ p q : Fin 2 → F, p ≠ 0 ∧ q ≠ 0 ∧ Z = Matrix.vecMulVec p q := by
  rw [Matrix.det_fin_two] at hd
  by_cases h00 : Z 0 0 = 0
  · by_cases h01 : Z 0 1 = 0
    · have h1 : Z 1 0 ≠ 0 ∨ Z 1 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hZ
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01, hcon.1, hcon.2]
      refine ⟨![0, 1], ![Z 1 0, Z 1 1], ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp at this
      · intro h
        have h10 := congrFun h 0
        have h11 := congrFun h 1
        simp at h10 h11
        rcases h1 with h | h
        · exact h h10
        · exact h h11
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h00, h01]
    · have h10 : Z 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left h01
      refine ⟨![1, Z 1 1 / Z 0 1], ![0, Z 0 1], ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · intro h
        have := congrFun h 1
        simp at this
        exact h01 this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h00, h10]
        field_simp
  · refine ⟨![1, Z 1 0 / Z 0 0], ![Z 0 0, Z 0 1], ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h 0
      simp at this
      exact h00 this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
      · field_simp
      · field_simp
        linear_combination hd

end CFSG.ClassicalInvolution.RouteD.Exotic

namespace CFSG
variable {K : Type} [Field K] {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)

include hτ hτ1 in
public theorem one_add_tau_add_sq : 1 + τ + τ ^ 2 = 0 := by
  have h : (τ - 1) * (1 + τ + τ ^ 2) = 0 := by linear_combination hτ
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hτ1
  · exact h0

end CFSG
