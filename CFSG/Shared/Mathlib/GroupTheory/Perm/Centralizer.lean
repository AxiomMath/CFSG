module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Centralizer

namespace CFSG.GH74.GLS.Th2.AltInv
open Equiv
open Equiv.Perm
open Subgroup
variable {m : ℕ}

public theorem nat_card_centralizer_two_two {σ : Perm (Fin m)} (h : σ.cycleType = {2, 2}) :
    Nat.card ↥(centralizer ({σ} : Set (Perm (Fin m)))) = (m - 4).factorial * 8 := by
  rw [nat_card_centralizer, h]
  simp [Multiset.toFinset_cons, Multiset.count_cons]
  ring

end CFSG.GH74.GLS.Th2.AltInv
