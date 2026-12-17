module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic

namespace CFSG.StandardType

public theorem sum_range_two_pow (n : ℕ) :
    (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; omega

end CFSG.StandardType

namespace CFSG.KS.PK

public theorem natRec_sum (F : Nat → Nat) (n : Nat) :
    Nat.rec (motive := fun _ => Nat) 0 (fun k acc => Nat.add acc (F k)) n =
      ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

end CFSG.KS.PK

namespace CFSG.SeitzReduction.OmegaPilot

public theorem sum_range_succ_shift {M : Type*} [AddCommGroup M] (f : ℕ → M) {m : ℕ} (hm : f m = f 0) :
    ∑ s ∈ Finset.range m, f (s + 1) = ∑ s ∈ Finset.range m, f s := by
  have h1 := Finset.sum_range_succ' f m
  have h2 := Finset.sum_range_succ f m
  rw [hm] at h2
  exact add_right_cancel (h1.symm.trans h2)

end CFSG.SeitzReduction.OmegaPilot

namespace CFSG.LieType.SeitzGeneration.HeisP

public theorem sum_range_shift {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ)
    (hn : f n = f 0) : ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range n, f i := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  rw [hn] at h2
  rw [h1] at h2
  exact add_right_cancel h2

end CFSG.LieType.SeitzGeneration.HeisP
