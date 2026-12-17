module

public import CFSG.Blueprint.Catalog
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Irred
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyLinearBinary
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall

namespace CFSG.LieType.SteinbergBR.AltFiveGL3
open Subgroup
open CFSG.QuasithinUnique.Setup.Family

public theorem nonempty_equiv_GL32 {E : Type} [Group E] (h : CFSG.Blueprint.LieModel E .PSL 3 2 1) :
    Nonempty (E ≃* GL32) := by
  rcases h with ⟨-, hc⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · obtain ⟨-, K, hK, hKf, hcard, ⟨e⟩⟩ := hc
    exact ⟨e.trans ((statedProjSL_equiv_of_card_two 3 K (by rw [hcard]; norm_num)).trans
      (slEquivGL 3))⟩
  all_goals exact absurd h0 (by norm_num)

end CFSG.LieType.SteinbergBR.AltFiveGL3
