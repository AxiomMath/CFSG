module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.K144Main
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GField
import CFSG.LocalAnalysis.GLTheoremA.S12.CanonInnBridge

namespace CFSG.LocalAnalysis.GLTheoremA.K144
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.LocalAnalysis.GLTheoremA.Y10GField (InnDiagKind FieldKind)

public theorem inner_of_innDiagKind {K : Type} [Group K] (hq : CFSG.Open.IsQuasisimple K) {α : MulAut K}
    {labK : GLALabel} (h : InnDiagKind (K ⧸ Subgroup.center K) labK (centerQuotAut K α)) :
    I144Inner K α := by
  have hcen := center_centerQuot_eq_bot hq
  obtain ⟨-, lab, hlam, hraw⟩ := h
  refine ⟨hq.1, lab, hlam, CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, -, u, hu, hind⟩
  refine ⟨hs, hna, (CanonInn.quotCenterEquivOfBot hcen).symm.trans θ, u, hu, ?_⟩
  intro k k' hkk'
  subst hkk'
  have h1 := hind (QuotientGroup.mk k) (QuotientGroup.mk (α k)) (centerQuotAut_mk K α k).symm
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  have e1 : (CanonInn.quotCenterEquivOfBot hcen).symm (QuotientGroup.mk k) =
      QuotientGroup.mk (QuotientGroup.mk k) := by
    rw [MulEquiv.symm_apply_eq, CanonInn.quotCenterEquivOfBot_mk]
  have e2 : (CanonInn.quotCenterEquivOfBot hcen).symm (QuotientGroup.mk (α k)) =
      QuotientGroup.mk (QuotientGroup.mk (α k)) := by
    rw [MulEquiv.symm_apply_eq, CanonInn.quotCenterEquivOfBot_mk]
  rw [e1, e2]
  exact h1

end CFSG.LocalAnalysis.GLTheoremA.K144
