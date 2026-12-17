module

public import CFSG.Foundations.Basic
public import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.Helpers

namespace CFSG.LocalAnalysis.RankThreeTheoremC

public theorem isQuasisimple_iff_cfsg (Q : Type*) [Group Q] :
    CFSG.Open.IsQuasisimple Q ↔ CFSG.IsQuasisimple Q := by
  constructor
  · intro h
    exact ⟨Group.isPerfect_def.mpr h.1, h.2,
      CFSG.ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian Q h⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1.commutator_eq_top, h2⟩

end CFSG.LocalAnalysis.RankThreeTheoremC
