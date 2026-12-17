module

public import CFSG.HardMathSupport.Lang.D4Three.NormalForm
import CFSG.LieType.AlgebraicGroups.FrobeniusDiagramRealized
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups
open CFSG.HardMathSupport.Lang.D4Three
set_option linter.unusedSectionVars false

public theorem cube_mem {F : Type} [Field F] (ε : ℕ) {x : ModGL Tag.D4 F}
    (hx : x ∈ adjointGroup Tag.D4 F) :
    (x * d4P F ^ ε) ^ 3 ∈ adjointGroup Tag.D4 F := by
  have hconj : ∀ y ∈ adjointGroup Tag.D4 F, d4P F ^ ε * y *
      (d4P F ^ ε)⁻¹ ∈ adjointGroup Tag.D4 F := fun y hy =>
    conj_mem_adjointGroup_of_map_eq (map_conj_pow_of_map_conj (d4P F)
      (map_conj_diagramMap TwistTag.D4 F (Or.inl rfl)) ε) y hy
  have hP3 : (d4P F ^ ε) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show d4P F ^ 3 = 1 from
      diagramMap_pow_order TwistTag.D4 F, one_pow]
  rw [graphType_cube_expand, hP3, mul_one]
  exact mul_mem (mul_mem hx (hconj _ hx)) (hconj _ (hconj _ hx))

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
