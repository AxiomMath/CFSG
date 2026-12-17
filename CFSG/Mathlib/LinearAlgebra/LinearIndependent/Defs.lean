module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.LinearIndependent.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.LinearIndependent.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem liSub {ι : Type*} [Subsingleton ι] {V : Type} {k : Type} [Field k] [AddCommGroup V] [Module k V]
    (v : ι → V) (h : ∀ i, v i ≠ 0) : LinearIndependent k v := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact linearIndependent_empty_type
  · exact LinearIndependent.of_subsingleton i (h i)

end CFSG
