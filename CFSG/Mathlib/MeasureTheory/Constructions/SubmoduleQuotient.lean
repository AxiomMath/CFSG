module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.Field.ZMod

/-!
# Supplementary lemmas for `Mathlib.MeasureTheory.Constructions.SubmoduleQuotient`

Lemmas about notions from `Mathlib.MeasureTheory.Constructions.SubmoduleQuotient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {U : Type} [AddCommGroup U] [Module (ZMod 2) U]

end

section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

end

end CFSG
