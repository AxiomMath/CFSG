module

public import CFSG.LieType.Universal.Unitary.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.StandardType.RCKRP
open Matrix
open CFSG.LieType.Universal.Unitary
open scoped MatrixGroups

public lemma antidiag_mul_self_aux {K : Type} [Field K] (n : ℕ) :
    (antidiag n : Matrix (Fin n) (Fin n) K) * antidiag n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · simp only [antidiag, of_apply, ↓reduceIte, one_mul, Fin.rev_rev, Matrix.one_apply]
    by_cases h : b = a
    · simp [h]
    · simp [h, Ne.symm h]
  · intro c _ hc
    simp [antidiag, hc]
  · simp

end CFSG.StandardType.RCKRP
