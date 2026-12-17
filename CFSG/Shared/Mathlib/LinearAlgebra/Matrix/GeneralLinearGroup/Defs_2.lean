module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace CFSG.ClassicalInvolution.Q3.TL4.MF163
open Matrix
open Matrix.ProjGenLinGroup
open scoped MatrixGroups
variable {K : Type*} [Field K]

public theorem mk_eq_one_iff {g : GL (Fin 2) K} :
    mk g = 1 ↔ ∃ a : K, (g : Matrix (Fin 2) (Fin 2) K) = a • 1 := by
  rw [mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, coe_scalar_eq_smul_one u⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply det_ne_zero_of_GL g
      rw [ha, zero_smul, Matrix.det_zero]
    refine ⟨Units.mk0 a ha0, ?_⟩
    apply Units.ext
    rw [coe_scalar_eq_smul_one, ha, Units.val_mk0]

end CFSG.ClassicalInvolution.Q3.TL4.MF163

namespace CFSG.RankThree.PartTwo.Sec4
open Matrix
variable {K : Type} [Field K]

public theorem trace_eq_zero_of_conj_eq_scalar_mul {g y : GL (Fin 3) K} {c : Kˣ} (hc : c ≠ 1)
    (h : g * y * g⁻¹ = GeneralLinearGroup.scalar (Fin 3) c * y) :
    (y : Matrix (Fin 3) (Fin 3) K).trace = 0 := by
  have ht := congrArg (fun A : GL (Fin 3) K => (A : Matrix (Fin 3) (Fin 3) K).trace) h
  simp only [Units.val_mul] at ht
  rw [Matrix.trace_units_conj, coe_scalar_eq_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul] at ht
  have hc' : (c : K) ≠ 1 := fun h1 => hc (Units.ext h1)
  have : ((c : K) - 1) * (y : Matrix (Fin 3) (Fin 3) K).trace = 0 := by linear_combination -ht
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc')

end CFSG.RankThree.PartTwo.Sec4
