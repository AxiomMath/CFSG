module

public import CFSG.LocalAnalysis.StandardType.GGL45NtExcEndPow
public import Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Monoid

namespace CFSG.StandardType
open CFSG
open CFSG.HardMathSupport.C14Exc

public theorem kgLangExcTorusAux_endPow_mul_prod {Γ : Type*} [Group Γ] (F : Γ →* Γ)
    (x z : Γ) (hFz : F z = z * x) (k : ℕ) :
    endPow F k z = z * ((List.range k).map fun i => endPow F i x).prod := by
  have hFstep : ∀ i, F (endPow F i x) = endPow F (i + 1) x := by
    intro i
    rw [endPow_apply, endPow_apply, Function.iterate_succ_apply', ← endPow_apply]
  induction k with
  | zero => simp [endPow_apply]
  | succ k ih =>
    have hstep : endPow F (k + 1) z = F (endPow F k z) := by
      rw [endPow_apply, Function.iterate_succ_apply', ← endPow_apply]
    rw [hstep, ih, map_mul, hFz]
    have hFP : F (((List.range k).map (fun i => endPow F i x)).prod) =
        ((List.range k).map (fun i => endPow F (i + 1) x)).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact hFstep i
    rw [hFP]
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rw [kgLangExcTorusAux_prod_range_mul_succ k (fun i => endPow F i x)]
    simp only [endPow_apply, Function.iterate_zero, id_eq]
    rw [mul_assoc]

end CFSG.StandardType
