module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.TensorProduct.Tower`

Lemmas about notions from `Mathlib.LinearAlgebra.TensorProduct.Tower` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Pointwise TensorProduct IsMulCommutative commutatorElement in
theorem square_zero_of_extendScalars
    {F F' V : Type*} [Field F] [Field F'] [Algebra F F']
    [AddCommGroup V] [Module F V] (T : Module.End F V)
    (hSq : (T - 1) ^ 2 = 0) :
    (T.baseChange F' - 1 : Module.End F' (F' ⊗[F] V)) ^ 2 = 0 := by
  have hbase :
      ((T - 1) ^ 2).baseChange F' =
        (T.baseChange F' - 1 : Module.End F' (F' ⊗[F] V)) ^ 2 := by
    rw [LinearMap.baseChange_pow, LinearMap.baseChange_sub, LinearMap.baseChange_one]
  simpa [hbase] using congrArg (fun S : Module.End F V => S.baseChange F') hSq

end CFSG
