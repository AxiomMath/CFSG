module

public import CFSG.GH74.GLS.C3.Layer1.Th2CaseISyl
public import CFSG.RankThree.Coprime.InvolutionFixedRankBound
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.GH74.GLS.C3.Layer1.St1Bal
public import CFSG.GH74.Generic.S3.Defs
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

namespace CFSG.GH74.Generic.BProg

open CFSG CFSG.GH74 CFSG.GH74.L5U5 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.S3 CFSG.Blueprint
  CFSG.Assembly.LowTwoRank Subgroup
open scoped commutatorElement

section Hl1

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem IsTerminalPair.isQuasisimple {x : G} {K : Subgroup G} (h : IsTerminalPair 2 x K) :
    IsQuasisimple ↥K :=
  CFSG.LocalCores.isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h.2.1.1) h.2.1.2.1

theorem CxK_le_centralizer {x : G} {K : Subgroup G} (hK : IsQuasisimple ↥K) :
    CxK x K ≤ centralizer (K : Set G) := fun _ hc =>
  Subgroup.mem_centralizer_iff.2 fun k hk => (GLS.Th2.commute_of_mem_cSec hK hc.2 k hk).symm

end Hl1

end CFSG.GH74.Generic.BProg
