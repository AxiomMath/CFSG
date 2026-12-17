module

public import CFSG.Open.RankThreeDefs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ChiefFactors.Core
import CFSG.LieType.BorelTits.Basic
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem sr628_centralizer_le_normalizer_oddCore (p : ℕ) [Fact p.Prime] (x : G) :
    centralizer ({x} : Set G) ≤
      normalizer (rankThreePrimeCore 2 (rankThreePrimeCore p (centralizer ({x} : Set G))) :
        Set G) :=
  fun _ hc => SmallRankE3.fit3_mem_normalizer_primeCore 2 _
    ((CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec p _).2.1 hc)

end CFSG.LocalAnalysis.RankThreeTheoremC
