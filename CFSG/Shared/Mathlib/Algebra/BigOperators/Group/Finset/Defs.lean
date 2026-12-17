module

public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace CFSG.Quasithin.B3

public theorem card_subtype_range (N : ℕ) (q : ℕ → Bool) :
    Nat.card {m : Fin N // q m.val = true} = ((List.range N).filter q).length := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    length_filter_range]
  exact Fin.sum_univ_eq_sum_range (fun i => if q i = true then 1 else 0) N

end CFSG.Quasithin.B3

namespace CFSG.KS.HNLocal.RowPf
open Finset

public theorem mulC_rec (A G CM3 RM n : Nat) :
    Nat.rec (motive := fun _ => Nat) (nat_lit 0)
      (fun k acc => Nat.add acc (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul (nat_lit 3) k)) CM3)
        (Nat.land (Nat.shiftRight G (Nat.mul (nat_lit 1729) k)) RM))) n =
      ∑ k ∈ range n, ((A >>> (3 * k)) &&& CM3) * ((G >>> (1729 * k)) &&& RM) :=
  recSum _ n

end CFSG.KS.HNLocal.RowPf
