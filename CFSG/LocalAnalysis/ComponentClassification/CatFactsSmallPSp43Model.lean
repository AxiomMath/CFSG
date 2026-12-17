module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsSmallModelConj
public import CFSG.GH74.KGroups.NativeChecks2
public import CFSG.GH74.Exceptional.UnitaryFourTwo
public import CFSG.GH74.Generic.Context
public import CFSG.Adapters.RankTwoModelTransports
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public meta import CFSG.GH74.KGroups.NativeChecks2
public meta import CFSG.Fischer.Classification.PartIII.Beta.Data
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsSmallPSp43ModelInputs
import Certificates.Kernel.Sporadic.PSp45.Direct
import Certificates.Kernel.Sporadic.PSp45.Facts

public section

namespace CFSG.ComponentClassification.CatFactsSmall.PSp43

open CFSG.GH74.KGroups CFSG.Certificates CFSG.Sporadic.Schreier Subgroup
open CFSG.GH74.Exceptional CFSG.Fischer.Classification.Beta CFSG.Assembly.LowTwoRank

local notation "P45" => Equiv.Perm (Fin 45)

theorem QP45_valid : QP45.check = true ∧ QP45.orderCertificate = 25920 :=
  CertificateChecks.KernelSpor.PSp45.facts.1

theorem QP45_ok : ValidSchreier QP45 := QP45_valid.1

theorem QA45_ok : ValidSchreier QA45 := CertificateChecks.KernelSpor.PSp45.validA.1

theorem x45_facts : orderIs x45 2 = true ∧ orderIs y45 5 = true ∧
    pairInvB ws45 x45 y45 = true :=
  CertificateChecks.KernelSpor.PSp45.facts.2.2.2.1

theorem cent_ok : centTrivCheck (elemsT QA45) x45 y45 = true := by
  rw [NativeChecks.centTrivCheck_enumA]
  exact CertificateChecks.KernelSpor.PSp45.centA

theorem QP45_closure : QP45.originalSubgroup = closure {x45, y45} := by
  rw [QP45, certificate_originalSubgroup]
  congr 1
  ext g
  simp [tab_eq]

theorem QA45_closure : QA45.originalSubgroup = closure {x45, y45, f45} := by
  rw [QA45, certificate_originalSubgroup]
  congr 1
  ext g
  simp [tab_eq]

theorem range_psi : psi.range = QP45.originalSubgroup := by
  have hY : psi.range = closure (Set.range tauPerm) := by
    rw [MonoidHom.range_eq_map, ← Y43_eq_top, MonoidHom.map_closure, ← Set.range_comp]
    congr 1
    ext g
    simp [psi_s43_eq]
  rw [hY]
  apply le_antisymm
  · rw [closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_iff_sift QP45 QP45_ok]
    exact List.all_eq_true.1 CertificateChecks.KernelSpor.PSp45.tauSift j (List.mem_finRange j)
  · rw [QP45_closure, closure_le]
    have hmem : ∀ i, tauPerm i ∈ closure (Set.range tauPerm) := fun i =>
      subset_closure ⟨i, rfl⟩
    rintro g (rfl | rfl)
    · exact hmem 0
    · exact mul_mem (mul_mem (mul_mem (hmem 31) (hmem 5)) (hmem 36)) (hmem 44)

@[expose] noncomputable def psp43EquivP : PSp43 ≃* QP45.originalSubgroup :=
  (MonoidHom.ofInjective psi_injective).trans (MulEquiv.subgroupCongr range_psi)

theorem equiv_of_lieModel {K : Type} [Group K] (h : Blueprint.LieModel K .PSp 2 3 1) :
    Nonempty (K ≃* QP45.originalSubgroup) := by
  obtain ⟨-, -, F, _, _, hF, ⟨e⟩⟩ := CFSG.GH74.Generic.lieModel_psp_data h
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = Fintype.card (ZMod 3) := by
    rw [← Nat.card_eq_fintype_card, hF, ZMod.card]
    rfl
  let φ : F ≃+* ZMod 3 := FiniteField.ringEquivOfCardEq hc
  let e₁ : StatedProj (StatedSp 2 F) ≃* PSp43 :=
    Adapters.RankTwoModelTransports.statedProjCongr (Adapters.RankTwoModelTransports.glCongr φ)
      (ClassicalInvolution.Upgrade.glCongr_statedSp φ 2)
      (Adapters.RankTwoModelTransports.glCongr_statedScalars φ)
  exact ⟨(e.trans e₁).trans psp43EquivP⟩

theorem exists_model {K : Type*} [Group K] (e : K ≃* QP45.originalSubgroup) :
    ∃ M : AutModel K P45, M.P = QP45.originalSubgroup ∧ M.A = QA45.originalSubgroup := by
  obtain ⟨h1, h2, h3⟩ := x45_facts
  exact autModel_exists QP45 QA45 QP45_ok QA45_ok x45 y45 QP45_closure 2 5 (by norm_num)
    (by norm_num) ws45 (by simp [ws45]) ((orderIs_iff _ (by norm_num)).1 h1)
    ((orderIs_iff _ (by norm_num)).1 h2) ((pairInvB_iff ws45 (by simp [ws45]) _ _).1 h3)
    (by rw [NativeChecks.pairCountB_eq_E, CertificateChecks.KernelSpor.PSp45.count, CertificateChecks.KernelSpor.PSp45.validA.2]) CertificateChecks.KernelSpor.PSp45.normOK cent_ok e

end CFSG.ComponentClassification.CatFactsSmall.PSp43

end

namespace CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux
open CFSG.ComponentClassification.CatFactsSmall.PSp43

public theorem _root_.CFSG.RankThree.GF2n.Parrott.spin_x45_mem : x45 ∈ QA45.originalSubgroup := by
  rw [QA45_closure]
  exact Subgroup.subset_closure (by simp)

end CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux

namespace CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux
open CFSG.ComponentClassification.CatFactsSmall.PSp43

public theorem _root_.CFSG.RankThree.GF2n.Parrott.spin_y45_mem : y45 ∈ QA45.originalSubgroup := by
  rw [QA45_closure]
  exact Subgroup.subset_closure (by simp)

end CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux

namespace CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux
open CFSG.ComponentClassification.CatFactsSmall.PSp43

public theorem f45_mem : f45 ∈ QA45.originalSubgroup := by
  rw [QA45_closure]
  exact Subgroup.subset_closure (by simp)

end CFSG.RankThree.GF2n.Parrott.CentralizerJoinQA45Aux

namespace CFSG.Quasithin.H13.F431.U42Aut
open CFSG.ComponentClassification.CatFactsSmall.PSp43 (QA45 QP45 f45)

public theorem _root_.CFSG.RankThree.GF2n.Parrott.card_QA45 : Nat.card QA45.originalSubgroup = 51840 := by
  rw [← CFSG.Certificates.RawSchreierDatum.orderCertificate_eq_card _
    CFSG.ComponentClassification.CatFactsSmall.PSp43.QA45_ok]
  exact CertificateChecks.KernelSpor.PSp45.validA.2

end CFSG.Quasithin.H13.F431.U42Aut

namespace CFSG.ComponentClassification.CatFactsSmall.PSp43
open CFSG.Certificates
open Subgroup

end CFSG.ComponentClassification.CatFactsSmall.PSp43

namespace CFSG.ComponentClassification.CatFactsSmall.PSp43
open CFSG.GH74.KGroups
open CFSG.Certificates
open Subgroup

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.card_QP45 : Nat.card QP45.originalSubgroup = 25920 := by
  rw [card_group QP45 QP45_ok, QP45_valid.2]

end CFSG.ComponentClassification.CatFactsSmall.PSp43

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open CFSG.Sporadic.Schreier
open CFSG.ComponentClassification.CatFactsSmall.PSp43

public theorem QP45_eq_closure : QP45.originalSubgroup = Subgroup.closure {s | s ∈ [x45, y45]} := by
  rw [QP45, certificate_originalSubgroup, tab_eq, tab_eq]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.CatFactsSmall.PSp43
open CFSG.Certificates
open Subgroup

public theorem _root_.CertificateChecks.KernelA45.y45_mem_P : y45 ∈ QP45.originalSubgroup := by
  rw [QP45_closure]
  exact subset_closure (by simp)

end CFSG.ComponentClassification.CatFactsSmall.PSp43

namespace CFSG.ComponentClassification.CatFactsSmall.PSp43
open CFSG.Certificates
open Subgroup

public theorem _root_.Certificates.Kernel.QP45W.x45_mem : x45 ∈ QP45.originalSubgroup := by
  rw [QP45_closure]
  exact subset_closure (by simp)

end CFSG.ComponentClassification.CatFactsSmall.PSp43
