module

public import CFSG.LieType.Chevalley.RankOneGaussian
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ClassicalInvolution.G2D4Models
open CFSG.LieType.Chevalley
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem HSL_conj_uSL_tt (t : Fˣ) (c : F) :
    HSL t * uSL c * (HSL t)⁻¹ = uSL ((t : F) ^ 2 * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SL2_ext <;> simp [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_HSL, Matrix.mul_apply,
    Fin.sum_univ_two]
  field_simp

end CFSG.ClassicalInvolution.G2D4Models

namespace CFSG.ComponentClassification.ExcSelector
open CFSG
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public theorem neg_one_ne_one_sl2 (hF : ringChar F ≠ 2) : (-1 : SL2 F) ≠ 1 := by
  intro h
  have := congrFun (congrFun (congrArg (fun g : SL2 F => (g : Matrix (Fin 2) (Fin 2) F)) h) 0) 0
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq] at this
  exact Ring.neg_one_ne_one_of_char_ne_two hF this

end CFSG.ComponentClassification.ExcSelector

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

public theorem u_mul_v_ne : (uSL 1 : SL2 K) * vSL 1 ≠ vSL 1 * uSL 1 := by
  intro h
  have := congrArg (fun g : SL2 K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
  simp [coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two] at this

end CFSG.HardMathSupport.Timmesfeld.Tables.Census
