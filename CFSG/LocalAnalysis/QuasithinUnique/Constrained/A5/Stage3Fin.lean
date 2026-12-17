module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Stage2
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Stage3FinInputs
public import Certificates.Certificate17027
public import Certificates.Certificate5952
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionSquareFieldAction
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Stage1
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.DoubleA3.Basic
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellMotion
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesBorel
public import CFSG.LocalAnalysis.SectionRank.EvenCover.Catalog
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiData
public import CFSG.LocalAnalysis.SectionRank.OddCover.CatalogOdd
public import CFSG.LocalAnalysis.SectionRank.SectionAssemblyBase
public import CFSG.LocalAnalysis.SectionRank.Sporadic.MathieuLocalBase
public import CFSG.LocalAnalysis.SectionRank.TitsCover
public import CFSG.Quasithin.Background.A3ComponentsAmbient
public import CFSG.Quasithin.Background.A3StructureBasic
public import CFSG.Quasithin.H13.J4Core
public import CFSG.Sporadic.J4.Simple
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M24
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.proposition_4_c
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Proposition82
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2Contragredient
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2RootGroups
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.ProjectiveSemilinear
public import Certificates.Certificate43
public import Certificates.Data.CFSGNative.SectionRank.J4Local
public meta import Certificates.Data.CFSGNative.SectionRank.J4Local


public section

namespace CFSG.QuasithinUnique.A5

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.QuasithinUnique.DoubleA3
  CFSG.QuasithinUnique.A5.Delta5 CFSG.QuasithinUnique.A5.Action CFSG.QuasithinUnique.A5.Split

theorem thRaw_mul' {r r' : RP} (h : inPraw r) (h' : inPraw r') :
    thRaw (rmul r r') = thRaw r + thRaw r' :=
  CertificateChecks.Batch17027.thRaw_mul_2 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2 r'.1 (mem_Evens.mpr h'.1.1) h'.1.2 r'.2 h'.2

theorem thRaw_ker'
    {r : RP} (h : inPraw r) (h0 : thRaw r = 0) : r = rone ∨ r = zraw :=
  CertificateChecks.Batch17027.thRaw_ker_3 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2 h0

theorem thRaw_q' {r : RP} (h : inPraw r) :
    (quadHyp (thRaw r) = 0 ∧ rmul r r = rone) ∨ (quadHyp (thRaw r) = 1 ∧ rmul r r = zraw) :=
  CertificateChecks.Batch17027.thRaw_q_5 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2

theorem thRaw_W0'
    {r : RP} (h : inPraw r) (h0 : thRaw r 0 = 0 ∧ thRaw r 2 = 0) : r.2 = 1 :=
  CertificateChecks.Batch17027.thRaw_W0_6 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2 h0

theorem Mt1_act' {r : RP} (h : inPraw r) :
    Mt1.mulVec (thRaw r) = thRaw (rmul (rmul gt1 r) gt1) :=
  CertificateChecks.Batch17027.Mt1_act_7 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2

theorem Ms01_act' {r : RP} (h : inPraw r) :
    Ms01.mulVec (thRaw r) = thRaw (rmul (rmul gs01 r) gs01) :=
  CertificateChecks.Batch17027.Ms01_act_8 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2

theorem Mk_act' {r : RP} (h : inPraw r) :
    Mk.mulVec (thRaw r) = thRaw (rmul (rmul gk r) gkinv) :=
  CertificateChecks.Batch17027.Mk_act_9 r.1 (mem_Evens.mpr h.1.1) h.1.2 r.2 h.2

theorem thRaw_pre'
    (v : V4) : inPraw (preraw v) ∧ thRaw (preraw v) = v :=
  ⟨⟨(CertificateChecks.Batch17027.thRaw_pre_4 v).1, (CertificateChecks.Batch17027.thRaw_pre_4 v).2.1⟩, (CertificateChecks.Batch17027.thRaw_pre_4 v).2.2⟩

theorem card_O4PlusTwo_le :
    Nat.card O4PlusTwo ≤ 72 := by
  have hq : ∀ g : O4PlusTwo, ∀ v : V4,
      quadHyp ((g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec v) = quadHyp v := fun g => g.2
  let col : O4PlusTwo → Fin 4 → V4 := fun g i =>
    (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec (Pi.single i 1)
  have hsum : ∀ g i j, quadHyp (col g i + col g j) = quadHyp ((Pi.single i 1 : V4) + Pi.single j 1) := by
    intro g i j
    have : col g i + col g j =
        (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec ((Pi.single i 1 : V4) + Pi.single j 1) := by
      simp only [col, Matrix.mulVec_add]
    rw [this]
    exact hq g _
  have hone : ∀ g i, quadHyp (col g i) = quadHyp (Pi.single i 1 : V4) := fun g i => hq g _
  let f : O4PlusTwo → O4Cols := fun g =>
    ⟨⟨col g 0, (hone g 0).trans CertificateChecks.Batch5952.quadHyp_single_0_check_0⟩,
      ⟨⟨col g 1, (hone g 1).trans CertificateChecks.Batch5952.quadHyp_single_1_check_1, (hsum g 0 1).trans CertificateChecks.Batch5952.quadHyp_single_0_1_check_2⟩,
      ⟨⟨col g 2, (hone g 2).trans CertificateChecks.Batch5952.quadHyp_single_2_check_3, (hsum g 0 2).trans CertificateChecks.Batch5952.quadHyp_single_0_2_check_4,
        (hsum g 1 2).trans CertificateChecks.Batch5952.quadHyp_single_1_2_check_5⟩,
      ⟨col g 3, (hone g 3).trans CertificateChecks.Batch5952.quadHyp_single_3_check_6, (hsum g 0 3).trans CertificateChecks.Batch5952.quadHyp_single_0_3_check_7,
        (hsum g 1 3).trans CertificateChecks.Batch5952.quadHyp_single_1_3_check_8, (hsum g 2 3).trans CertificateChecks.Batch5952.quadHyp_single_2_3_check_9⟩⟩⟩⟩
  have hf : Function.Injective f := by
    intro g g' h
    have h0 : col g 0 = col g' 0 := congrArg (fun z => z.1.1) h
    have h1 : col g 1 = col g' 1 := congrArg (fun z => z.2.1.1) h
    have h2 : col g 2 = col g' 2 := congrArg (fun z => z.2.2.1.1) h
    have h3 : col g 3 = col g' 3 := congrArg (fun z => z.2.2.2.1) h
    have hc : ∀ i, col g i = col g' i := by
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    apply Subtype.ext
    apply Units.ext
    ext a b
    have := congrFun (hc b) a
    simpa [col, Matrix.mulVec_single_one] using this
  calc Nat.card O4PlusTwo ≤ Nat.card O4Cols := Nat.card_le_card_of_injective f hf
    _ = 72 := by rw [Nat.card_eq_fintype_card, CertificateChecks.Batch17027.card_O4Cols_23]

end CFSG.QuasithinUnique.A5
