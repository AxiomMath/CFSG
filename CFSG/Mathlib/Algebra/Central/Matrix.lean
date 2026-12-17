module

public import Init.Core
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Central.Matrix`

Lemmas about notions from `Mathlib.Algebra.Central.Matrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma tcPSL_commute_of_mem_adjoin_set {N : ℕ} {F : Type} [Field F]
    {T : Set (Matrix (Fin N) (Fin N) F)} {g : Matrix (Fin N) (Fin N) F}
    (hg : ∀ a ∈ T, g * a = a * g) {x : Matrix (Fin N) (Fin N) F}
    (hx : x ∈ Algebra.adjoin F T) : g * x = x * g := by
  have hle : Algebra.adjoin F T ≤
      Subalgebra.centralizer F ({g} : Set (Matrix (Fin N) (Fin N) F)) := by
    apply Algebra.adjoin_le
    intro a ha
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hg a ha
  have hmem := hle hx
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact hmem _ rfl

end CFSG
