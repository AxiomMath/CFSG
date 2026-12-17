module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L63Perfect

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.AGLEmbedding
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x : G} {z : G}

public theorem p65_plane65 (hS : Situation G p P M) (hx : Point P M x) (hz : Central P z) :
    Plane65 p P M x z where
  prime := hS.prime
  five_le := hS.p_ge
  catalog := catalogSimpleSections_of_isKProper hS.toGlobal.d1Global.kProper M
    (fun h => hx.not_le (h ▸ le_top))
  plane := plane_of_central hS hx hz
  sylow_le := hS.sylow_le
  z_central := hz.centralizes
  four_le := hS.four_le_pRank
  rank_centralizer := hx.pRank_centralizer_le hS
  sylow_centralizer := hx.sylow
  perfect := fun N _ hN => eq_top_of_isPGroup_quotient hS N hN

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
