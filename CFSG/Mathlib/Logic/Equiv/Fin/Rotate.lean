module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Supplementary lemmas for `Mathlib.Logic.Equiv.Fin.Rotate`

Lemmas about notions from `Mathlib.Logic.Equiv.Fin.Rotate` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finRotate3_symm_zero : (finRotate 3).symm 0 = 2 := by decide

theorem finRotate_symm_one : (finRotate 3).symm 1 = 0 := by decide

theorem finRotate_symm_two : (finRotate 3).symm 2 = 1 := by decide

theorem oaG_finRotate_castSucc {k : ℕ} {j : Fin (k + 3)}
    (hj : j ≠ Fin.last (k + 2)) :
    finRotate (k + 4) (Fin.castSucc j) = Fin.castSucc (finRotate (k + 3) j) := by
  apply Fin.ext
  rw [coe_finRotate (i := Fin.castSucc j)]
  simp only [Fin.val_castSucc]
  rw [coe_finRotate (i := j)]
  rw [ite_eq_right (Fin.castSucc_ne_last j), ite_eq_right hj]

theorem oaG_finRotate_castSucc_last {k : ℕ} :
    finRotate (k + 4) (Fin.castSucc (Fin.last (k + 2))) = Fin.last (k + 3) := by
  exact finRotate_of_lt (n := k + 3) (k := k + 2) (by omega : k + 2 < k + 3)

theorem spFour_rotate {s : ℕ} (β : Fin (s + 3) ≃ Fin (s + 3)) :
    ((finRotate (s + 3)).symm.trans β) 0 = β (Fin.last (s + 2)) ∧
      ∀ m : Fin (s + 2), ((finRotate (s + 3)).symm.trans β) m.succ = β m.castSucc := by
  refine ⟨?_, fun m => ?_⟩
  · rw [Equiv.trans_apply]
    congr 1
  · rw [Equiv.trans_apply]
    congr 1
    rw [Equiv.symm_apply_eq]
    ext
    rw [coe_finRotate, ite_eq_right (Fin.castSucc_lt_last m).ne, Fin.val_succ, Fin.val_castSucc]

theorem val_finRotate_mod' {p : ℕ} (_hp : 0 < p) (k : Fin p) :
    ((finRotate p k : Fin p) : ℕ) = ((k : ℕ) + 1) % p := by
  have : NeZero p := ⟨_hp.ne'⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

end CFSG

end

namespace CFSG.StandardType

public theorem oaG_pi2_castSucc_last {k n : ℕ} {π₁' π₂' : Fin (k + 4) ≃ Fin n}
    (hπ₂' : π₂' = (finRotate (k + 4)).trans π₁') :
    π₂' (Fin.castSucc (Fin.last (k + 2))) = π₁' (Fin.last (k + 3)) := by
  rw [hπ₂', Equiv.trans_apply, oaG_finRotate_castSucc_last]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem oaG_pi2_castSucc_of_ne_last {k n : ℕ} {π₁' π₂' : Fin (k + 4) ≃ Fin n}
    (hπ₂' : π₂' = (finRotate (k + 4)).trans π₁') {j : Fin (k + 3)}
    (hj : j ≠ Fin.last (k + 2)) :
    π₂' (Fin.castSucc j) = π₁' (Fin.castSucc (finRotate (k + 3) j)) := by
  rw [hπ₂', Equiv.trans_apply, oaG_finRotate_castSucc hj]

end CFSG.StandardType
