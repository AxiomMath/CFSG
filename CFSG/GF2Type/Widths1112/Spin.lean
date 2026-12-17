module

public import CFSG.Sporadic.HS.SmallF2Spec
public import Certificates.Data.CFSGNative.GF2W1112.Spin
import CFSG.Mathlib.Algebra.Field.ZMod

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.GF2W1112 CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native
open scoped Matrix

namespace CFSG.GF2Type.Widths1112

theorem toVecD_dotProduct_w12 (d x y : ℕ) :
    toVecD d x ⬝ᵥ toVecD d y = if w12Dot d x y = true then 1 else 0 := by
  unfold w12Dot
  rw [foldl_dot_zmod]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [dotProduct, ← Fin.sum_univ_eq_sum_range
      (fun j => if (x.testBit j && y.testBit j) = true then (1 : ZMod 2) else 0) d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toVecD_apply, toVecD_apply]
  cases x.testBit j.val <;> cases y.testBit j.val <;> simp

theorem w12QN_spec (d : ℕ) (Qm : Array ℕ) (x : ℕ) :
    toVecD d x ⬝ᵥ (rowsMatrix d Qm *ᵥ toVecD d x) =
      if w12QN d (transposeRows d Qm) x = true then 1 else 0 := by
  rw [rowsMatrix_mulVec, toVecD_dotProduct_w12]
  rfl

theorem w12BN_spec (d : ℕ) (Fm : Array ℕ) (x y : ℕ) :
    toVecD d x ⬝ᵥ (rowsMatrix d Fm *ᵥ toVecD d y) =
      if w12BN d (transposeRows d Fm) x y = true then 1 else 0 := by
  rw [rowsMatrix_mulVec, toVecD_dotProduct_w12]
  rfl

end CFSG.GF2Type.Widths1112
