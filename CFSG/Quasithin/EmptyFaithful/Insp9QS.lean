module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.Quasithin

namespace Insp9

variable {Q : Type*} [Group Q]

theorem not_qs_of_equiv_perm {n : ℕ} (hn : 2 ≤ n) (e : Q ≃* Equiv.Perm (Fin n)) :
    ¬ CFSG.IsQuasisimple Q := by
  intro hq
  have hp : Group.IsPerfect Q := hq.1
  let f : Q →* ℤˣ := Equiv.Perm.sign.comp e.toMonoidHom
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have h1 : f (e.symm (Equiv.swap a b)) = -1 := by
    simp [f, Equiv.Perm.sign_swap hab]
  have h2 := perfect_sign_eq_one f (e.symm (Equiv.swap a b))
  rw [h1] at h2
  exact absurd h2 (by decide)

end Insp9

end CFSG.Quasithin
