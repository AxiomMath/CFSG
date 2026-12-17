module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {K : Type*} [Field K]

theorem finrank_wedge4 : Module.finrank K (⋀[K]^2 (Fin 4 → K)) = 6 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rfl

end

end CFSG
