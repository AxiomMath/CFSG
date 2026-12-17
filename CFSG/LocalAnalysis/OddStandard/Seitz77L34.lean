module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsSmallL34Out
public import CFSG.LocalAnalysis.OddStandard.Seitz77Setup
import CFSG.Shared.LocalAnalysis.ComponentClassification.PSL3FourExactModel

public section

namespace CFSG.OddStandard.Seitz77

open Subgroup CFSG.ComponentClassification

variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

theorem Hyp.commutator_eq_top (h : Hyp G A) : commutator ↥A = ⊤ := h.standard.1.1

theorem Hyp.nonempty_equiv_S (h : Hyp G A) :
    Nonempty (↥A ⧸ center ↥A ≃* PSL3Four.S) :=
  EvenSporadicStandard.L34Q8.nonempty_equiv_S_of_lieModel h.model

end CFSG.OddStandard.Seitz77
