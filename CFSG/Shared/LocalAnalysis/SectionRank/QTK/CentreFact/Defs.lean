module

public import CFSG.LocalAnalysis.SectionRank.QTK.CentreFact.Defs
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.SectionRank.QTK.CentreFact
open Subgroup
open CFSG.Open

public theorem _root_.CFSG.SectionRank.QTK.CentreFact.OddBound.of_mulEquiv {S T : Type} [Group S] [Group T] [Finite S] [Finite T] {r : ℕ}
    (hr : 1 < r) (e : S ≃* T) (h : OddBound r T) : OddBound r S := by
  intro R hR hR2
  have hR' : R.map e.toMonoidHom ≠ ⊥ := fun hb =>
    hR ((Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp hb)
  calc CFSG.Open.pRank r (normalizer (R : Set S))
      ≤ CFSG.Open.pRank r ((normalizer (R : Set S)).map e.toMonoidHom) :=
        CFSG.SectionRank.pRank_le_map hr e.toMonoidHom e.injective _
    _ ≤ CFSG.Open.pRank r (normalizer ((R.map e.toMonoidHom : Subgroup T) : Set T)) :=
        CFSG.SectionRank.pRank_mono hr (Subgroup.le_normalizer_map _)
    _ ≤ 2 := h _ hR' (hR2.map _)

end CFSG.SectionRank.QTK.CentreFact
