module

public import CFSG.GF2Type.SmithTypeE.E8.ModFacts
import CFSG.GF2Type.SmithTypeE.E8.SfAct

namespace CFSG.GF2Type.SmithTypeE.E8.F
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.Quasithin.SmithCurtis
open CFSG.Quasithin.SmithCurtis.Chev
open CFSG.SeitzReduction
open CFSG.SeitzReduction.EPilot
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

public theorem isRootInvol_pinnedElt {β : Fin (Tag.rank .E7) → ℤ} (hβ : IsRoot .E7 β) :
    IsRootInvol (pinnedElt .E7 β (1 : ZMod 2)) := by
  obtain ⟨w, hw⟩ := exists_smul_highRoot_eq (τ := .E7) (Or.inr (Or.inl rfl)) hβ
  show IsConj _ _
  refine isConj_iff.2 ⟨nWC .E7 (ZMod 2) w, ?_⟩
  rw [nWC_mul_xtheta_mul_inv, hw]

end CFSG.GF2Type.SmithTypeE.E8.F
