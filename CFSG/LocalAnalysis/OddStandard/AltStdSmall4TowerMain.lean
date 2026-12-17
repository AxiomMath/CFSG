module

public import CFSG.LocalAnalysis.OddStandard.AltStdSmall4TowerFactsMain
import Certificates.Kernel.Tower.SlTower
import Certificates.Kernel.Tower.WrTower

public section

namespace CFSG.OddStandard.AltStdSmall4.Tower

open Subgroup CFSG.SCATWreath

variable {G : Type} [Group G] [Finite G] {t : G}

theorem wrFalse_holds : WrFalse :=
  wrFalse_of_towerFacts Certificates.KernelTower.towerFacts_wr

theorem slFalse_holds : SlFalse :=
  slFalse_of_towerFacts Certificates.KernelTower.towerFacts_sl

end CFSG.OddStandard.AltStdSmall4.Tower
