module

public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Supplementary lemmas for `Mathlib.Data.Finsupp.Basic`

Lemmas about notions from `Mathlib.Data.Finsupp.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {k : Type} {E : Type} [Field k] [Field E]

theorem mapRange_ι_add (ι : k →+* E) {d : ℕ} (v w : Fin d →₀ k) :
    Finsupp.mapRange ι ι.map_zero (v + w) =
      Finsupp.mapRange ι ι.map_zero v + Finsupp.mapRange ι ι.map_zero w := by
  ext a
  simp

end

end CFSG
