module

public import CFSG.LocalAnalysis.StandardType.GGE6DepModelDefs
public import Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NoncommRing

namespace CFSG.StandardType.E6Dep

public lemma mat_sub_one_sq {T : Mat6} (h2 : T * T = 1) :
    (T - 1) * (T - 1) = T - 1 := by
  have h : (T - 1) * (T - 1) = T * T - T - T + 1 := by noncomm_ring
  rw [h, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
      | exact zmod_entry_diag _
      | exact zmod_entry_off _

end CFSG.StandardType.E6Dep
