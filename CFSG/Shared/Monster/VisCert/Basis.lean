module

public import CFSG.Monster.VisCert.Basis
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.Monster.Schur
open CFSG.Monster
open CFSG.Monster.Code
open CFSG.Monster.SpinLattice
open CFSG.Monster.VisCert

public theorem dec_one_shiftLeft (i : Fin 24) : dec (1 <<< (i : ℕ)) = ellCls i := by
  unfold dec
  rw [Finset.sum_eq_single i]
  · simp [bvec_apply, Nat.one_shiftLeft]
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [bvec_apply, Nat.one_shiftLeft, this]
  · simp

end CFSG.Monster.Schur
