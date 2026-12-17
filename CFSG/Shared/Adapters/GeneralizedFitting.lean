module

public import CFSG.GH74.GLS.Bg.Statements
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.Adapters.GeneralizedFitting
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Bender1970_19

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1.BenderProof
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open CFSG.GorensteinWalter
open scoped commutatorElement

public theorem Fs_eq {G : Type} [Group G] [Finite G] (M : Subgroup G) :
    Fs M = generalizedFittingSubgroupOf M := by
  rw [← generalizedFittingSubgroupOf_subgroup_top_eq M, gfs_top_eq]
  rfl

end CFSG.GH74.GLS.Stage2.Bender.Thm1.BenderProof
