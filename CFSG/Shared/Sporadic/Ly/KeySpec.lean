module

public import CFSG.Sporadic.Ly.KeySpec
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace CFSG.Sporadic.Ly

public theorem fold7_eq (f : ℕ → ℕ) :
    ((Nat.fold 7 (fun l _ acc => acc + f l) 0 : ℕ) : ZMod 5) = ∑ l : Fin 7, (f l.val : ZMod 5) := by
  rw [fold_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun l => (f l : ZMod 5)) 7]

end CFSG.Sporadic.Ly
