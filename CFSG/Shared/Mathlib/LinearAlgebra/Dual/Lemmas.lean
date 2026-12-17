module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux

public theorem sep {E M : Type*} [Field E] [AddCommGroup M] [Module E M] (N : Submodule E M)
    (A : Finset E) (d : ℕ) (hA : d < A.card) (w : ℕ → M)
    (h : ∀ a ∈ A, ∑ k ∈ Finset.range (d + 1), a ^ k • w k ∈ N) : ∀ k ≤ d, w k ∈ N := by
  classical
  intro k hk
  have key : ∀ φ : Module.Dual E (M ⧸ N), φ (N.mkQ (w k)) = 0 := by
    intro φ
    have hpoly : ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (φ (N.mkQ (w j))) * Polynomial.X ^ j = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A (fun a ha => ?_) ?_
      · have h1 : N.mkQ (∑ j ∈ Finset.range (d + 1), a ^ j • w j) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact h a ha
        have h2 := congrArg φ h1
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h2
        rw [Polynomial.eval_finsetSum]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) hA
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_add_one_iff.1 (Finset.mem_range.1 hj))
    have hk' : k < d + 1 := Nat.lt_add_one_iff.2 hk
    have := congrArg (fun p => p.coeff k) hpoly
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk'] using this
  have := (Module.forall_dual_apply_eq_zero_iff E (N.mkQ (w k))).1 key
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux
