module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

namespace CFSG

open scoped commutatorElement MatrixGroups in
open Subgroup in
public theorem center_sl_eq_bot (K : Type*) [Field K] [CharP K 2] :
    center (SL(2, K)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
  have hr1 : r = 1 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
  rw [mem_bot]
  apply Subtype.ext
  rw [← hA, hr1, map_one, Matrix.SpecialLinearGroup.coe_one]

end CFSG
