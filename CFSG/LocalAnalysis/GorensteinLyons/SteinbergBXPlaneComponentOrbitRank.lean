module

public import CFSG.ClassicalGroups.UnitaryFlag.GramForm
public import CFSG.LocalAnalysis.ComponentInitial.SteinbergBUProjectivePlaneCentralizer
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder

public section

namespace CFSG.LocalAnalysis.GorensteinLyons

open Subgroup CFSG.Open CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.ClassicalGroups.UnitaryFlag
open scoped Pointwise

variable {G : Type*} [Group G]

@[expose] def orbitConjugates (B K : Subgroup G) : Set (Subgroup G) :=
  {M | ∃ b ∈ B, M = CFSG.conjugate K b}

end CFSG.LocalAnalysis.GorensteinLyons
