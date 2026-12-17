module

public import CFSG.Quasithin.MS93.S36Frat
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

namespace CFSG.Quasithin.MS93.S37

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.Fan86.Univ
open CFSG.Quasithin.MS93.S36

variable {G : Type} [Group G] [Finite G] {M T L : Subgroup G}

theorem exists_critical (h : PUHyp M T L) (hb : critDist (puAmalgam h.le) = 2) :
    ∃ ψ : MulAut ↥T, ¬ Z0q M T ≤ tImage ψ (pCoreOf 2 M) := by
  obtain ⟨α', hc, hgeo⟩ := exists_isCritical_geo _ h.hyp20 h.critDist_pos (PU.isMVtx_baseA _)
    (adj_baseA_baseB (puAmalgam h.le))
  have hd : (puAmalgam h.le).treeGraph.dist (baseA _) α' = 2 := hc.2.1.trans hb
  have hadj : (puAmalgam h.le).treeGraph.Adj (baseB _) α' := by
    have := adj_geo (puAmalgam h.le) (u := baseA _) (w := α') (i := 1) (by omega)
    rwa [hgeo, geo_of_le _ (by omega)] at this
  obtain ⟨ψ, rfl⟩ := (puAmalgam.adj_baseB_iff_mulAut h.le α').mp hadj
  refine ⟨ψ, fun hle => hc.2.2 ?_⟩
  rw [S36.qv_inr h, puAmalgam.zm_baseA, imM_le_imM_iff h.le (Z0q_le M T)]
  exact hle

end CFSG.Quasithin.MS93.S37
