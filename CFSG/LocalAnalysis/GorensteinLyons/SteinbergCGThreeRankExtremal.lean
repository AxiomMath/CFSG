module

public import CFSG.LocalAnalysis.GorensteinLyons.SteinbergCGCoreOrthogonal
public import CFSG.LocalAnalysis.GorensteinLyons.SteinbergBLSmallBinaryOrthogonal

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LocalAnalysis.GorensteinLyons

open Subgroup CFSG.RankThree.GroupTheory.SteinbergBY SteinbergCG
open CFSG.ComponentClassification.PerfectAutomorphisms (centerQuotientHom)
open TauCeti.QuadraticMap (orthogonalGroup)
open scoped commutatorElement IsMulCommutative

namespace SteinbergCG

section Transport

variable {H G : Type*} [Group H] [Group G] {f : H →* G} {B : Subgroup H}

end Transport

end SteinbergCG

end CFSG.LocalAnalysis.GorensteinLyons
