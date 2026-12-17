module

public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL48TBPosition
import CFSG.LocalAnalysis.StandardType.GGNbrLangTypeALift

namespace CFSG.StandardType

public theorem ggTableBPosition_of_mulEquiv {p : ℕ} {M : Type} [Group M]
    {L' E : Subgroup M} {R R' : Type} [Group R] [Group R']
    {I : Set (MulAut R)} {I' : Set (MulAut R')} (e : R ≃* R')
    (hI : ∀ φ ∈ I, MulAut.congr e φ ∈ I')
    {θ : L' ⧸ Subgroup.center L' ≃* R} {hE : E ≤ Subgroup.normalizer (L' : Set M)}
    (hP : GGTableBPosition p L' E I θ hE) :
    GGTableBPosition p L' E I' (θ.trans e) hE := by
  obtain ⟨hperf, hEA, hcard, h4, h5, h6, h7⟩ := hP
  exact ⟨hperf, hEA, hcard, fun x => by
    rw [NbrLangTypeA.ggLAut_trans]
    exact hI _ (h4 x), h5, h6, h7⟩

end CFSG.StandardType
