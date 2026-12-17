module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.GeoAdj
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.ReducedAlgebra
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.GeoDualPair
public import CFSG.LieType.Universal.SpinOmega.Range
public import CFSG.LieType.Universal.Spin.Generation.Eichler
import CFSG.Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.LinearAlgebra.QuadraticForm.Basic

public section

namespace CFSG.StandardType.ClassicalPosition.Geo

open CFSG.LieType.Universal

theorem polar_mulVec_eq_polar_formAdj_mulVec {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F))
    (hG : IsUnit (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)).det)
    (a : Matrix ι ι F) (x y : ι → F) :
    QuadraticMap.polar Q (a.mulVec x) y =
      QuadraticMap.polar Q x ((formAdj (RingHom.id F)
        (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)) a).mulVec y) := by
  rw [nbrpom_polar_eq_dot Q, nbrpom_polar_eq_dot Q,
    nbrpom_dotProduct_mulVec_transpose a x
      ((LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)).mulVec y),
    cpOm_formAdj_mulVec hG y]

end CFSG.StandardType.ClassicalPosition.Geo
