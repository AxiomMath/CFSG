module

public import CFSG.LocalAnalysis.GorensteinLyons.SteinbergBXPlaneComponentOrbitRank
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.LocalAnalysis.GorensteinLyons

open Subgroup CFSG.Open CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.ClassicalGroups.UnitaryFlag
open scoped commutatorElement

variable {G : Type*} [Group G]

@[simp] theorem cfsgConjugate_one (Y : Subgroup G) : CFSG.conjugate Y 1 = Y := by
  ext x
  rw [GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv]
  simp

end CFSG.LocalAnalysis.GorensteinLyons
