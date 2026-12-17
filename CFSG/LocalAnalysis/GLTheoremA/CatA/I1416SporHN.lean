module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporRows
public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelSporHN
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalModel
public import CFSG.LieType.Multipliers.U62Sylow
public import CFSG.LocalAnalysis.ComponentClassification.AS76bSec8ExcF4O2
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreEven
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreL34
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreRes
public import CFSG.LocalAnalysis.GLTheoremA.CatA.YS1011I1416Small
public import CFSG.LocalAnalysis.GLTheoremA.S10.Bridge
public import CFSG.LocalAnalysis.GLTheoremA.S10.Inputs105
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsBeta
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsSetup
public import CFSG.LocalAnalysis.GLTheoremA.S11.Inputs16
public import CFSG.LocalAnalysis.GLTheoremA.S11.InputsCE
public import CFSG.LocalAnalysis.GLTheoremA.S11.InputsElim
public import CFSG.LocalAnalysis.SeitzReduction.CrossCharInputs
public import CFSG.LocalAnalysis.SeitzReduction.RankOneBranches
public import CFSG.LocalAnalysis.SeitzReduction.RankOneHypStarDef
public import CFSG.Quasithin.Vol2.Ch5Sec1L34FiveA7
public import CFSG.Quasithin.Vol2.Ch6Sec1Lem4SpA
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Dickson.I271.I1416HN

open CFSG.HardMathSupport.Dickson.I271
open CFSG.Open CFSG.Blueprint CFSG.Sporadic.HNSchreier
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Solomon.Coordinator.LieComp CFSG.HardMathSupport.Timmesfeld
  CFSG.HardMathSupport.Timmesfeld.Coordinator CFSG.HardMathSupport.Timmesfeld.Tables.Census
  CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier
open CFSG.LocalAnalysis.GLTheoremA.I1416Rows
open scoped commutatorElement


theorem compOK_f (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) :
    CompOK 5 fJ := by
  obtain ⟨hcomm, -, -, -, hC, hcardI, -, hder, -⟩ := CFSG.Sporadic.HNOddCore.ctuc_hn_five_centralizer_perfect_factor
  have hsimple : IsSimpleGroup ↥IJ :=
    (CFSG.ClassicalGroups.Unitary.fam_PSU_simplicity IJ 3 5 1 CFSG.RankThree.PartOne.HNB.model_IJ).2
  have : Finite ↥IJ := Nat.finite_of_card_ne_zero (by rw [hcardI]; norm_num)
  have hLC : IJ ≤ Subgroup.centralizer ({fJ} : Set ↥JH) := fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.2 (hcomm fJ (Subgroup.mem_zpowers _) x hx).symm
  have hnp : ¬ (Nat.card ↥IJ).Prime := by
    rw [hcardI]
    norm_num
  have hnab : ∃ a b : ↥IJ, a * b ≠ b * a := exists_noncomm_of_simple_not_prime (S := ↥IJ) hnp
  have h5 : 5 ∣ Nat.card ↥IJ := by
    rw [hcardI]
    norm_num
  have hk : Nat.card ↥(Subgroup.centralizer ({fJ} : Set ↥JH)) = Nat.card ↥IJ * 5 ^ 1 := by
    rw [hC, hcardI]
    norm_num
  have hT : TypeOK 5 ↥IJ :=
    typeOK_of_not_chev (not_isChevSimple_two_of_card hb (a := 4) (m := 7875)
      (by rw [hcardI]; norm_num) (by decide) (by norm_num) (by norm_num))
  have : Finite ↥JH := by
    have : Nat.card ↥JH ≠ 0 := by rw [card_JH]; norm_num
    exact Nat.finite_of_card_ne_zero this
  refine compOK_of_shapeRkAt (Good := fun T _ => TypeOK 5 T) (Rk := fun _ _ => True)
    Nat.prime_five ?_ fun _ _ h => h
  refine shapeRkAt_of_data Nat.prime_five (fun _ _ _ _ e h => TypeOK.of_mulEquiv e h)
    (fun _ _ _ _ _ h => h) fJ IJ hLC ?_ hsimple hnab h5 hk hT trivial
  intro g hg l hl
  have h1 : ⁅g, l⁆ ∈
      ⁅Subgroup.centralizer ({fJ} : Set ↥JH), Subgroup.centralizer ({fJ} : Set ↥JH)⁆ :=
    Subgroup.commutator_mem_commutator hg (hLC hl)
  rw [hder] at h1
  have h3 : g * l * g⁻¹ = ⁅g, l⁆ * l := by
    rw [commutatorElement_def]; group
  rw [h3]
  exact IJ.mul_mem h1 hl

theorem compOK_JH (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) (k : ↥JH)
    (hk5 : orderOf k = 5) : CompOK 5 k := by
  have : Finite JH := by
    have : Nat.card JH ≠ 0 := by rw [card_JH]; norm_num
    exact Nat.finite_of_card_ne_zero this
  by_cases h5A : ∃ e : ℕ, IsConj k (fJ ^ e)
  · obtain ⟨e, he⟩ := h5A
    obtain ⟨c, hc⟩ := isConj_iff.1 he
    have hko : orderOf (fJ ^ e) = 5 := by
      rw [← hc]
      exact (Monster.GMS.orderOf_conj_aux c k).trans hk5
    have hcent : Subgroup.centralizer ({fJ ^ e} : Set JH) = Subgroup.centralizer ({fJ} : Set JH) :=
      centralizer_pow_eq (by rw [hko, CFSG.Sporadic.HNOddCore.orderOf_fJ]) (by rw [CFSG.Sporadic.HNOddCore.orderOf_fJ]; norm_num)
    have hok : CompOK 5 (fJ ^ e) := by
      intro I hI
      rw [hcent] at hI
      exact compOK_f hb I hI
    have := CompOK.of_mulEquiv Nat.prime_five (MulAut.conj c⁻¹) hok
    rw [MulAut.conj_apply, ← hc, show c⁻¹ * (c * k * c⁻¹) * c⁻¹⁻¹ = k by group] at this
    exact this
  · push Not at h5A
    have hord : Nat.card ↥(Subgroup.centralizer ({k} : Set JH)) ∣ 2 ^ 14 * 3 * 5 ^ 6 :=
      hnFiveOrders_holds k hk5 h5A
    have hO := hnFiveRest_of_orders hnFiveOrders_holds k hk5 h5A
    by_cases h3 : 3 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set JH))
    · have h9 : ¬ 3 ^ 2 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set JH)) := fun h => by
        have := h.trans hord
        norm_num at this
      obtain ⟨Q, hQC, hQn, hQs, s, hsC, hso, hq⟩ := hnFiveMoved_holds k hk5 h5A h3
      exact compOK_of_no_comp (hnNoComp_of_normal_solvable hQC hQn hQs hO hord
        (hnMoved_of_sylow hQC hQn h9 hsC hso hq))
    · have hcop : Nat.Coprime (Nat.card ↥(Subgroup.centralizer ({k} : Set JH))) 3 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3 |>.symm
      have hd : Nat.card ↥(Subgroup.centralizer ({k} : Set JH)) ∣ 2 ^ 14 * 5 ^ 6 := by
        have e : 2 ^ 14 * 3 * 5 ^ 6 = 3 * (2 ^ 14 * 5 ^ 6) := by ring
        rw [e] at hord
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop hord
      exact compOK_of_pConstrained Nat.prime_five
        (pConstrainedShape_of_solvable Nat.prime_five (isSolvable_of_card_dvd_two_five hd) hO)

set_option maxRecDepth 20000 in
theorem row_HN_five
    (hOut : CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo)
    (hbr : CFSG.HardMathSupport.Timmesfeld.Tables.Census.SporadicBridges)
    (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) :
    I1416SporRow .HN 5 := by
  have hfin : Finite ↥JH := by
    have : Nat.card ↥JH ≠ 0 := by rw [card_JH]; norm_num
    exact Nat.finite_of_card_ne_zero this
  have e : CFSG.Blueprint.NativeSporadic.HN ≃* ↥JH := CFSG.Sporadic.HNSchreier.hnEquivJ
  have hs : IsSimpleGroup ↥JH :=
    @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.HNSchreier.fam_hn_certified_simplicity.2 e.symm
  have hpr : ¬ (Nat.card ↥JH).Prime := by rw [card_JH]; norm_num
  have hnc : ∃ a c : ↥JH, a * c ≠ c * a :=
    @RankThree.PartTwo.Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card ↥JH _ hfin hs hpr
  have b : ↥JH ≃* (TauCeti.CFSGIndex.sporadic .HN).Group := e.symm.trans (hbr .HN).some
  exact @row_of_model .HN 5 ↥JH _ hfin hs hOut b hnc (compOK_JH hb)

end CFSG.HardMathSupport.Dickson.I271.I1416HN
