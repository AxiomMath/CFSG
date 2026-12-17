module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Nilpotent
import CFSG.GH74.GLS.IVK.Proofs2.Ivk47abShape
import Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab

public theorem kl_mul_adj : ∀ p q r s : ZMod 3, p * s - q * r = -1 →
    (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![-s, q; r, -p] = 1 := by
  decide

end CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab
