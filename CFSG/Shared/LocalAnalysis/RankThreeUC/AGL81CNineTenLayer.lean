module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTen
import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTenLayer

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12.TwelveCtx
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC.AGL81C
variable {G : Type} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}

public theorem cStarL_normal (hp : p.Prime) (H : Subgroup G) : (cStarL p H).Normal := by
  have hchar : (CFSG.layer (StarGroup p H)).Characteristic :=
    CFSG.LocalCores.layer_characteristic
  rw [cStarL_eq_centralizer_layer hp H]
  infer_instance

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12.TwelveCtx
