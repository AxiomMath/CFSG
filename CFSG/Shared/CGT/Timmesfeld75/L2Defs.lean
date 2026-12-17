module

public import CFSG.CGT.Timmesfeld75.L2Defs
public import CFSG.Timmesfeld.RankOne.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Timmesfeld.RankOne.SL2

namespace CFSG.RankThree.GF2n.Tim77
open scoped IsMulCommutative
open CFSG.CGT.Timmesfeld75
open CFSG.Timmesfeld
open CFSG.Timmesfeld.RankOne
open Matrix
open scoped MatrixGroups

public theorem utri_eq_upperUnipotent (F : Type) [Field F] : utri F = upperUnipotent F := by
  ext g
  rw [mem_utri_iff, mem_upperUnipotent_iff F]
  have e : ∀ s : F, utriElt s = upperElt F s := fun s =>
    SL_ext_entries (by simp [utriElt_apply_00, upperElt]) (by simp [utriElt_apply_01, upperElt])
      (by simp [utriElt_apply_10, upperElt]) (by simp [utriElt_apply_11, upperElt])
  simp only [e]

end CFSG.RankThree.GF2n.Tim77
