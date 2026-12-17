module

public import CFSG.LieType.SteinbergBRParabolicTransport
import CFSG.Mathlib.Data.Matrix.Mul

namespace CFSG.Quasithin.QP
open Matrix
open CFSG.LieType.SteinbergBR.BlockPar
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
public theorem radU_mul_self {n : ℕ} {W : Submodule F (Fin n → F)} {g : SpecialLinearGroup (Fin n) F}
    (hg : g ∈ radU F W) : g * g = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  apply eq_one_of_forall_mulVec
  intro v
  rw [← mulVec_mulVec]
  have h1 : (g : Matrix (Fin n) (Fin n) F) *ᵥ ((g : Matrix (Fin n) (Fin n) F) *ᵥ v - v) =
      (g : Matrix (Fin n) (Fin n) F) *ᵥ v - v := hg.2 _ (hg.1 v)
  rw [mulVec_sub] at h1
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  funext i
  have h3 := congrFun h1 i
  simp only [Pi.sub_apply] at h3
  linear_combination h3 + (((g : Matrix (Fin n) (Fin n) F) *ᵥ v) i - v i) * h2

end CFSG.Quasithin.QP
