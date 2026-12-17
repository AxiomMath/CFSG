module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Dimension.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Dimension.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem latc_linearIndependent_coeff {V : Type} [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    {Λ : Type} [Fintype Λ] {h' : Option Λ → V} (hind : LinearIndependent (ZMod p) h')
    {a b : Option Λ → ZMod p} (h : ∑ j, a j • h' j = ∑ j, b j • h' j) : a = b := by
  funext j
  have h0 : ∑ i, (a - b) i • h' i = 0 := by
    simp only [Pi.sub_apply, sub_smul]
    rw [Finset.sum_sub_distrib, h, sub_self]
  have h1 := (Fintype.linearIndependent_iff.mp hind (a - b)) h0 j
  have h2 : a j - b j = 0 := by simpa [Pi.sub_apply] using h1
  exact sub_eq_zero.mp h2

end CFSG
