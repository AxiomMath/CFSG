module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.Adapters.SpecialLinearPerfect

namespace CFSG.Quasithin.G11

public theorem g119_isPerfect_generalLinearGroup_zmod2 {n : ℕ} (hn : 3 ≤ n) :
    Group.IsPerfect (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) := by
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :=
    ClassicalModels.specialLinear_isPerfect_of_three_le hn
  refine Group.IsPerfect.ofSurjective
    (f := (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* _)) ?_
  intro g
  have hg : g ∈ MonoidHom.range
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* _) := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hg

end CFSG.Quasithin.G11
