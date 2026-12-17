module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.WithConv
import CFSG.Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace CFSG.StandardType.SLRest

public theorem card_GL_eq_pow_mul_odd {K : Type} [Field K] [Finite K] {Q : ℕ} (hK : Nat.card K = Q)
    (hQ : Even Q) (hQ2 : 2 ≤ Q) (d : ℕ) :
    ∃ u, Odd u ∧ Nat.card (GL (Fin d) K) = Q ^ (d * (d - 1) / 2) * u := by
  have : Fintype K := Fintype.ofFinite K
  refine ⟨_, odd_prod_pow_sub_one hQ hQ2 d, ?_⟩
  rw [Matrix.card_GL_field, Fintype.card_eq_nat_card, hK, ← sum_fin_val,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_sub_pow_eq_mul i.2.le

end CFSG.StandardType.SLRest
