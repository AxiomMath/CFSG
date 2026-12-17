module

public import CFSG.Quasithin.Background.B2FactorizationResidual
public import CFSG.Quasithin.Vol2.Ch11SecD557NatA
public import CFSG.Quasithin.Vol2.Ch11StatementsB

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecD

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13
open CFSG.Assembly.LowTwoRank (StatedSL)
open CFSG.Quasithin.SL3Model
open scoped MatrixGroups

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G} {n : ℕ}

theorem isSL3_four (h1102 : Stmt11_0_2) (h : Hyp11 G T L I n) (hSL3 : KindSL3 L (fsuV T I) n)
    (hn : n = 2) : IsSL3 4 (↥L ⧸ CFSG.pCore 2 ↥L) := by
  obtain ⟨_, -, -, ⟨eL⟩, -⟩ := h1102 G T L I n h
  obtain ⟨F, _, _, hF, ⟨eS⟩⟩ := hSL3
  exact ⟨F, inferInstance, inferInstance, by rw [hF, hn]; norm_num,
    ⟨eL.trans (eS.trans (statedSLEquiv' 3 F).symm)⟩⟩

end CFSG.Quasithin.Vol2.Ch11.SecD
