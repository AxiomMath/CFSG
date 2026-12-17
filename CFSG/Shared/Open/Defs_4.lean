module

public import CFSG.Open.Defs
import CFSG.Blueprint.Chevalley

namespace CFSG.Quasithin.G11.G118
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isQuasisimple_of_mulEquiv_alt_five (e : G ≃* ↥(alternatingGroup (Fin 5))) :
    CFSG.Open.IsQuasisimple G := by
  have hsimp : IsSimpleGroup ↥(alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup G := e.isSimpleGroup
  have hcenter := center_eq_bot_five e
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · exfalso
      have h1 : Subgroup.center G = ⊤ := (commutator_eq_bot_iff_center_eq_top G).1 h
      rw [hcenter] at h1
      have : Nontrivial G := e.toEquiv.nontrivial
      exact bot_ne_top h1
    · exact h
  · let coord : (G ⧸ Subgroup.center G) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot
    exact coord.isSimpleGroup

end CFSG.Quasithin.G11.G118
