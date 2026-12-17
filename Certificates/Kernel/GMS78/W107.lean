module

public import Certificates.Kernel.GMS78.W107Chk
public import Certificates.Kernel.GMS78.Coset.XGRuP12
public import CFSG.Certificates.Kernel.GMS78RuCzmSound
public import CFSG.Certificates.Kernel.Misc.Coset.PG

public section

set_option maxRecDepth 100000

namespace CertificateChecks.KernelGMS78

open CFSG.CosetTable CFSG.KC.MiscCoset CFSG.KC.GMS CFSG.ComponentClassification.GMS78.RuCz
  CFSG.ComponentClassification.GMS78.RuAsm

theorem p12_eq : p12Rels.map encW = CFSG.KBRoute.XGRuP12.rels := by rfl

theorem wp12_eq : CFSG.KBRoute.XGRuP12.T1.words =
    (subsetOf 9 [0, 1, 2, 3, 4, 5]).map fun x => [(x.val, true)] := by rfl

theorem czm_index : (genSub {r | r ∈ p12Rels.map FreeGroup.mk}
      (subsetOf sub9.length [0, 1, 2, 3, 4, 5])).FiniteIndex ∧
    (genSub {r | r ∈ p12Rels.map FreeGroup.mk} (subsetOf sub9.length [0, 1, 2, 3, 4, 5])).index ≤
      24 := by
  have t := CFSG.KBRoute.XGRuP12.t1
  unfold CFSG.KBRoute.XGRuP12.T1.ok at t
  exact genSub_index_le_of_tableOk _ p12_eq t (by decide) CFSG.KBRoute.XGRuP12.top _ wp12_eq

theorem nMulT_eq (p q) : CFSG.GMS78RuN.nMulT p q = Gen.nMulT CFSG.GMS78RuN.nBetaTab
    CFSG.GMS78RuN.nTwTab CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis p q := rfl

theorem nEvalW_eq (w) : CFSG.GMS78RuN.nEvalW w = Gen.nEvalW CFSG.GMS78RuN.nBetaTab
    CFSG.GMS78RuN.nTwTab CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis CFSG.GMS78RuN.nImg
    CFSG.GMS78RuN.nImgInv w := rfl

theorem czmZ0_eq : czmZ0Check = Gen.czmZ0CheckG CFSG.GMS78RuN.nBetaTab CFSG.GMS78RuN.nTwTab
    CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis CFSG.GMS78RuN.nImg CFSG.GMS78RuN.nImgInv ruZ0Word := by
  rw [czmZ0Check, Gen.czmZ0CheckG, nEvalW_eq]

theorem czmLetter_eq : czmLetterCheck = Gen.czmLetterCheckG CFSG.GMS78RuN.nBetaTab
    CFSG.GMS78RuN.nTwTab CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis CFSG.GMS78RuN.nImg
    CFSG.GMS78RuN.nImgInv := by
  simp only [czmLetterCheck, Gen.czmLetterCheckG, czmConj, Gen.czmConjG, nMulT_eq]

theorem czmJ_eq : czmJCheck = Gen.czmJCheckG CFSG.GMS78RuN.nBetaTab CFSG.GMS78RuN.nTwTab
    CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis CFSG.GMS78RuN.nImg CFSG.GMS78RuN.nImgInv czmJWord := by
  simp only [czmJCheck, Gen.czmJCheckG, czmSame, Gen.czmSameG, czmConjW, Gen.czmConjWG, czmConj,
    Gen.czmConjG, nMulT_eq, nEvalW_eq]

theorem czmRep_eq : czmRepCheck = Gen.czmRepCheckG CFSG.GMS78RuN.nBetaTab CFSG.GMS78RuN.nTwTab
    CFSG.GMS78RuN.nCols CFSG.GMS78RuN.nBasis CFSG.GMS78RuN.nImg CFSG.GMS78RuN.nImgInv czmRep := by
  simp only [czmRepCheck, Gen.czmRepCheckG, czmSame, Gen.czmSameG, czmConjW, Gen.czmConjWG, czmConj,
    Gen.czmConjG, nMulT_eq, nEvalW_eq]

theorem czmInvol_eq : czmInvolCheck = Gen.czmInvolCheckG CFSG.GMS78RuSim.glList := rfl

open CFSG.ComponentClassification.GMS78 in
theorem certificate107 : ((CFSG.CosetTable.genSub {r | r ∈ RuCz.p12Rels.map FreeGroup.mk}
        (CFSG.CosetTable.subsetOf RuCz.sub9.length [0, 1, 2, 3, 4, 5])).FiniteIndex ∧
      (CFSG.CosetTable.genSub {r | r ∈ RuCz.p12Rels.map FreeGroup.mk}
        (CFSG.CosetTable.subsetOf RuCz.sub9.length [0, 1, 2, 3, 4, 5])).index ≤ 24) ∧
    RuCz.czmZ0Check = true ∧ RuCz.czmLetterCheck = true ∧
    RuCz.czmJCheck = true ∧ RuCz.czmRepCheck = true ∧ RuCz.czmInvolCheck = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := czm_sound _ _ _ _ CFSG.GMS78RuS.sBasis _ _ _ _ ruZ0Word czmJWord
    czmRep CFSG.GMS78RuSim.glList bindNC_ok inv_ok gll_ok bindTW_ok bindImg_ok zero_ok nmR_all
    id_ok img_ok xp_ok z0p_ok kz0_ok kletter_ok kj_ok krep_ok kinvol_ok CertificateChecks.KernelGMS78.glOK_glList'
  exact ⟨czm_index, czmZ0_eq ▸ h1, czmLetter_eq ▸ h2, czmJ_eq ▸ h3, czmRep_eq ▸ h4,
    czmInvol_eq ▸ h5⟩

end CertificateChecks.KernelGMS78

end
