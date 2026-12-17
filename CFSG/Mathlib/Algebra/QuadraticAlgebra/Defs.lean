module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.QuadraticAlgebra.Defs`

Lemmas about notions from `Mathlib.Algebra.QuadraticAlgebra.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Matrix
variable {F : Type} [Field F] (μ : F)

theorem card_quadAlg : Nat.card (QuadraticAlgebra F μ 0) = Nat.card F * Nat.card F := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd μ 0), Nat.card_prod]

theorem finite_quadAlg [Finite F] : Finite (QuadraticAlgebra F μ 0) :=
  Finite.of_equiv _ (QuadraticAlgebra.equivProd μ 0).symm

end

section

theorem k328r7p_im_sum (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} (s : Finset ι) (f : ι → QuadraticAlgebra F 1 1) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, QuadraticAlgebra.im_add, ih]

theorem k328r7p_re_sum (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} (s : Finset ι) (f : ι → QuadraticAlgebra F 1 1) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, QuadraticAlgebra.re_add, ih]

end

end CFSG
