module

public import Init.Data.List.Sort.Basic
import Init.Data.Int.Order
import Init.Data.List.Pairwise
import Init.Data.List.Perm
import Init.Data.List.Sort.Lemmas
import Init.Omega.Constraint
import Init.Omega.Int
import Init.Omega.LinearCombo
import Init.Omega.Logic

namespace CFSG.KS.SporSch.VOrb.TowerLib

public theorem mergeSort_lt {l : List Nat} (hl : l.Nodup) :
    (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (· < ·) := by
  have h1 := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have h2 : (l.mergeSort fun a b => decide (a ≤ b)).Nodup :=
    (List.mergeSort_perm l _).nodup_iff.2 hl
  exact (h1.and h2).imp fun ⟨h3, h4⟩ => Nat.lt_of_le_of_ne (by simpa using h3) h4

end CFSG.KS.SporSch.VOrb.TowerLib
