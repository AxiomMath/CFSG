module

public import CFSG.LieType.Chevalley.C2E6ExteriorCubeKernel
public import CFSG.RankThree.GF2n.Smith81.S81A5Basic

public section

namespace CFSG.RankThree.GF2n.Smith81.A5Cube

open Matrix exteriorPower

variable {K : Type*} [Field K]

theorem rho_eq_cubeEnd (g : GL (Fin 6) K) :
    rho K g = CFSG.LieType.Chevalley.ExteriorCube.cubeEnd (g : Matrix (Fin 6) (Fin 6) K) := by
  rw [CFSG.LieType.Chevalley.ExteriorCube.cubeEnd_apply, Matrix.toLin'_apply']
  simp only [rho, TauCeti.extPowerRep, Representation.exteriorPower_apply, TauCeti.stdRep_apply]

theorem rho_mul (g g' : GL (Fin 6) K) : rho K (g * g') = rho K g * rho K g' := by
  simp only [rho_eq_cubeEnd, map_mul]

theorem rho_eq_one_iff (g : GL (Fin 6) K) :
    rho K g = 1 ↔ ∃ l : K, l ^ 3 = 1 ∧ (g : Matrix (Fin 6) (Fin 6) K) = l • 1 := by
  rw [rho_eq_cubeEnd]
  exact CFSG.LieType.Chevalley.ExteriorCube.cubeEnd_eq_one_iff _

theorem rho_smul (c : K) {g g' : GL (Fin 6) K}
    (h : (g' : Matrix (Fin 6) (Fin 6) K) = c • (g : Matrix (Fin 6) (Fin 6) K)) :
    rho K g' = c ^ 3 • rho K g := by
  have hM : (g' : Matrix (Fin 6) (Fin 6) K) =
      (c • (1 : Matrix (Fin 6) (Fin 6) K)) * (g : Matrix (Fin 6) (Fin 6) K) := by
    rw [h, smul_mul_assoc, one_mul]
  rw [rho_eq_cubeEnd, rho_eq_cubeEnd, hM, map_mul,
    CFSG.LieType.Chevalley.ExteriorCube.cubeEnd_smul_one, smul_mul_assoc, one_mul]

end CFSG.RankThree.GF2n.Smith81.A5Cube

end

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open CFSG.RankThree.GF2n.Smith81.A5Cube
open Matrix
variable {K : Type*} [Field K]

public theorem m5a_rho_mul_apply (g h : GL (Fin 6) K) (ξ : Cube K) :
    rho K (g * h) ξ = rho K g (rho K h ξ) := by
  rw [rho_mul, mul_apply_eq_comp]

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open Matrix
variable {K : Type} [Field K]

public theorem qn_rho_mul (g h : GL (Fin 6) K) (ξ : Cube K) :
    rho K (g * h) ξ = rho K g (rho K h ξ) := by
  rw [rho_mul, mul_apply_eq_comp]

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open CFSG.RankThree.GF2n.Smith81.A5Cube
variable {K : Type*} [Field K]

public theorem rho_inv_cancel_apply (c : GL (Fin 6) K) (η : Cube K) :
    rho K c⁻¹ (rho K c η) = η := by
  rw [← m5a_rho_mul_apply, inv_mul_cancel, rho_one_scr, one_apply_eq_self]

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open Matrix
variable {K : Type} [Field K]

public theorem qn_rho_inv_apply (P : GL (Fin 6) K) (x : Cube K) :
    rho K P (rho K P⁻¹ x) = x := by
  rw [← qn_rho_mul, mul_inv_cancel, qn_rho_one, one_apply_eq_self]

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open CFSG.RankThree.GF2n.Smith81.A5Cube
variable {K : Type*} [Field K]

public theorem rho_conj_apply (c x : GL (Fin 6) K) (η : Cube K) :
    rho K (c * x * c⁻¹) (rho K c η) = rho K c (rho K x η) := by
  rw [m5a_rho_mul_apply, rho_inv_cancel_apply, m5a_rho_mul_apply]

end CFSG.RankThree.GF2n.Smith81.A5Cube
