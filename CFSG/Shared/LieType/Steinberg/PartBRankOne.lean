module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.LieType.Steinberg.PartB
import CFSG.Mathlib.Tactic.Matrix.Swaps
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ClassicalInvolution.RouteD.SpAdapt
open Matrix
open CFSG.LieType.Steinberg (sl2Upper sl2Lower)
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem scalar_of_twisted {C : Matrix (Fin 2) (Fin 2) F} (hC : IsUnit C.det) (σ : F ≃+* F)
    (h : ∀ t : SL(2, F), C * (t : Matrix (Fin 2) (Fin 2) F).map σ =
      (t : Matrix (Fin 2) (Fin 2) F) * C) :
    (∀ x, σ x = x) ∧ ∃ a : F, a ≠ 0 ∧ C = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨c00, c01, c10, c11, rfl⟩ : ∃ c00 c01 c10 c11 : F, C = !![c00, c01; c10, c11] :=
    ⟨C 0 0, C 0 1, C 1 0, C 1 1, Matrix.eta_fin_two C⟩
  have hup : ∀ x : F, c10 * x = 0 ∧ c00 * σ x = x * c11 := fun x => by
    have := h (sl2Upper x)
    rw [HardMathSupport.Dickson.Sec6.I923.TriD4A2.sl2U_coe, map_fin_two] at this
    simp only [map_one, map_zero, Matrix.mul_fin_two] at this
    have e1 := congrFun (congrFun this 0) 0
    have e2 := congrFun (congrFun this 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at e1 e2
    refine ⟨by linear_combination -e1, by linear_combination e2⟩
  have hlo : ∀ x : F, c01 * σ x = 0 := fun x => by
    have := h (sl2Lower x)
    rw [HardMathSupport.Dickson.Sec6.I923.TriD4A2.sl2L_coe, map_fin_two] at this
    simp only [map_one, map_zero, Matrix.mul_fin_two] at this
    have e1 := congrFun (congrFun this 0) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one] at e1
    linear_combination e1
  have h10 : c10 = 0 := by simpa using (hup 1).1
  have h01 : c01 = 0 := by simpa using hlo 1
  have h00 : c00 = c11 := by simpa using (hup 1).2
  have hdet : c00 * c11 ≠ 0 := by
    have := hC
    rw [Matrix.det_fin_two_of, h10, h01] at this
    simpa using this.ne_zero
  have hc0 : c00 ≠ 0 := left_ne_zero_of_mul hdet
  refine ⟨fun x => ?_, c00, hc0, ?_⟩
  · have := (hup x).2
    rw [← h00] at this
    have := mul_left_cancel₀ hc0 (this.trans (mul_comm x c00))
    exact this
  · rw [h10, h01, ← h00]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end CFSG.ClassicalInvolution.RouteD.SpAdapt
