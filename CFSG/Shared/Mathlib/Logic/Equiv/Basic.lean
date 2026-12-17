module

public import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Basic

namespace CFSG

public theorem exists_perm_pair {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n), π i = a ∧ π j = b := by
  refine ⟨(Equiv.swap i a).trans (Equiv.swap (Equiv.swap i a j) b), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) hab
    have h1 := Equiv.swap_apply_eq_iff.mp h.symm
    rw [Equiv.swap_apply_right] at h1
    exact hij h1.symm
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

end CFSG
