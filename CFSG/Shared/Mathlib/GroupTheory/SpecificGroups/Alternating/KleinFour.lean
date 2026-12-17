module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148K

public theorem not_isSolvable_alt_seven : ¬ Group.IsSolvable (alternatingGroup (Fin 7)) := by
  intro hs
  have := alt7_simple
  have hcomm : ∀ a b : alternatingGroup (Fin 7), a * b = b * a :=
    IsSimpleGroup.comm_iff_isSolvable.mpr hs
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h12 : (1 : Fin 7) ≠ 2 := by decide
  have h13 : (1 : Fin 7) ≠ 3 := by decide
  have h1 : (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2) ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]; decide
  have h2 : (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 3) ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h13]; decide
  have key : (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2) *
      (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 3) ≠
      (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 3) *
        (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2) := by
    decide
  exact key (congrArg Subtype.val (hcomm ⟨_, h1⟩ ⟨_, h2⟩))

end CFSG.RankThree.PartTwo.Sec14.Ronan148K
