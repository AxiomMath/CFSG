module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import CFSG.LieType.Universal.Spin.Action
import CFSG.Mathlib.LinearAlgebra.QuadraticForm.Basic

public section

namespace CFSG.StandardType.TableC

open CFSG.LieType.Universal

theorem spinMatrix_isometry {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) (x : spinGroup Q) :
    Matrix.transpose ((Spin.spinMatrix Q x : GL ι F) : Matrix ι ι F) *
        LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) *
        ((Spin.spinMatrix Q x : GL ι F) : Matrix ι ι F) =
      LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) :=
  og_isometry_of_quad Q _ (Spin.spinMatrix_mem Q x)

end CFSG.StandardType.TableC

end
