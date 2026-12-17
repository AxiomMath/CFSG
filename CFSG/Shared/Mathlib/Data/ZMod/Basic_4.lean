module

public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.Q35Natural
open scoped commutatorElement
variable {Γ : Type*} [Group Γ] [Finite Γ]

omit [Finite Γ] in
omit [Finite Γ] in
public lemma class_trans {Z : Subgroup Γ} {x y w : Γ} (h1 : x * y⁻¹ ∈ Z) (h2 : y * w⁻¹ ∈ Z) :
    x * w⁻¹ ∈ Z := by
  rw [show x * w⁻¹ = (x * y⁻¹) * (y * w⁻¹) by group]
  exact Z.mul_mem h1 h2

end CFSG.LocalAnalysis.UniquenessCase.UC22.Q35Natural
