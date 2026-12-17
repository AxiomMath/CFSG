module

public import CFSG.LocalAnalysis.GLTheoremA.ExcClubList
public import CFSG.HardMathSupport.Solomon.LocalBalance.PartIInputs2
public import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_Defs
import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_TablesA
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import CFSG.Open.StatedCenterThree
import CFSG.Open.StatedSUFieldChange
import CFSG.Quasithin.Background.GoldschmidtListedSolv
import CFSG.ClassicalInvolution.PerfectCase.Basic
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Index
public import CFSG.Adapters.LinearCatalog
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
import CFSG.Shared.HardMathSupport.Solomon.LocalBalance.PartIInputs2

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Timmesfeld.ComponentBalance

@[expose] def IsExcShape (X : Type) [Group X] : Prop :=
  Nat.card (Subgroup.center X) = 3 ∧ catalogIs (X ⧸ Subgroup.center X) excIndex

theorem isExcShape_of_isHatSix {X : Type} [Group X] (h : IsHatSix X) : IsExcShape X :=
  ⟨h.2.1, .alternating 6 (by norm_num), Or.inl rfl, by exact h.2.2⟩

theorem isExcShape_of_isHatSeven {X : Type} [Group X] (h : IsHatSeven X) : IsExcShape X :=
  ⟨h.2.1, .alternating 7 (by norm_num), Or.inr rfl, by exact h.2.2⟩

theorem isExcShape_of_isHatMTwentyTwo {X : Type} [Group X] (h : IsHatMTwentyTwo X) :
    IsExcShape X :=
  ⟨h.2.1, .sporadic .M22, rfl, h.2.2⟩

theorem isL2TwoPowOdd_of_isLTwoOddPow {X : Type*} [Group X] (h : IsLTwoOddPow X) :
    IsL2TwoPowOdd X := by
  obtain ⟨F, hF, hfin, n, hn, hn1, hcard, ⟨e⟩⟩ := h
  have : Fintype F := Fintype.ofFinite F
  have : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn0 : n ≠ 0 := by omega
  have hchar : CharP F 2 := by
    refine charP_of_card_eq_prime_pow (f := n) ?_
    rw [← Nat.card_eq_fintype_card, hcard]
  have hc : Fintype.card F = Fintype.card (GaloisField 2 n) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, GaloisField.card 2 n hn0]
  refine ⟨n, Nat.odd_iff.2 hn, hn1, ⟨e.trans ?_⟩⟩
  exact ((CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 F).symm.trans
    (SL2Char2.mulEquivPSL F)).trans
    (CFSG.Adapters.RankTwoModelTransports.projectiveSpecialLinearGroupCongr (Fin 2)
      (FiniteField.ringEquivOfCardEq hc))

theorem isExcShape_of_isSLThreeExc {X : Type} [Group X] (h : IsSLThreeExc X) : IsExcShape X := by
  obtain ⟨F, hF, hfin, h9, ⟨e⟩⟩ := h
  have h3 : 3 ∣ Nat.card F - 1 := by omega
  obtain ⟨q, _, hqc, ⟨φ⟩⟩ := exists_primePower_card_eq F
  have hv : (TauCeti.LieTypeIndex.A 2 q).Valid := by
    rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
      TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]
    simp only [hqc]
    omega
  refine ⟨?_, .lie ⟨.A 2 q, hv⟩, ?_, ⟨?_⟩⟩
  · rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact CFSG.Open.StatedCenterThree.card_center_statedSL_three h3
  · show q.card % 9 = 4 ∨ q.card % 9 = 7
    rw [hqc]
    exact h9
  · let e₁ : X ≃* Matrix.SpecialLinearGroup (Fin 3) F :=
      e.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 3 F).symm
    exact ((QuotientGroup.congr _ _ e₁ (Subgroup.map_center_eq e₁)).trans
      (CFSG.Adapters.RankTwoModelTransports.projectiveSpecialLinearGroupCongr (Fin 3) φ)).trans
      (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 2 q hv).symm

theorem isExcShape_of_isSUThreeExc {X : Type} [Group X] (hX : CFSG.Open.IsQuasisimple X)
    (h : IsSUThreeExc X) : IsExcShape X := by
  obtain ⟨F, hF, hfin, q, hFq, hq9, ⟨e⟩⟩ := h
  have hq2 := CFSG.Open.StatedCenterThree.two_le_of_card_eq_sq hFq
  have h3 : 3 ∣ q + 1 := by omega
  have hq3 : 3 ≤ q := by
    by_contra hlt
    obtain rfl : q = 2 := by omega
    have hs : Group.IsSolvable (StatedSU 3 (2 ^ 1) F) :=
      CFSG.Quasithin.isSolvable_statedSU_one (by simpa using hFq)
    exact CFSG.ClassicalInvolution.not_isSolvable_of_open_isQuasisimple hX
      (Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  obtain ⟨Q, _, hQc, ⟨φ⟩⟩ := exists_primePower_sq_card_eq F hFq hq2
  have hv : (TauCeti.LieTypeIndex.twistedA 2 Q).Valid := by
    rw [TauCeti.LieTypeIndex.valid_iff]
    refine ⟨⟨le_rfl, fun _ => ?_⟩, fun h => h⟩
    show 3 ≤ Q.card
    rw [hQc]
    exact hq3
  have hQ' : Q.p ^ Q.exponent = q := (TauCeti.PrimePower.card_def Q).symm.trans hQc
  subst hQ'
  have hFq' : Nat.card (GaloisField Q.p (2 * Q.exponent)) = (Q.p ^ Q.exponent) ^ 2 := by
    rw [GaloisField.card _ _ (by have := Q.exponent_pos; omega), ← pow_mul, mul_comm]
  have e₃ : X ≃* StatedSU 3 (Q.p ^ Q.exponent) (GaloisField Q.p (2 * Q.exponent)) :=
    e.trans (CFSG.Open.StatedSUFieldChange.statedSUEquiv φ 3 _)
  refine ⟨?_, .lie ⟨.twistedA 2 Q, hv⟩, ?_, ⟨?_⟩⟩
  · rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact CFSG.Open.StatedCenterThree.card_center_statedSU_three hFq h3
  · show Q.card % 9 = 2 ∨ Q.card % 9 = 5
    rw [TauCeti.PrimePower.card_def]
    exact hq9
  · exact ((QuotientGroup.congr _ _ e₃ (Subgroup.map_center_eq e₃)).trans
      (QuotientGroup.quotientMulEquivOfEq (k3_center_statedSU_three_eq hFq' h3))).trans
      (CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 2 Q hv).symm

theorem isExcShape_of_types {X : Type} [Group X] (hX : CFSG.Open.IsQuasisimple X)
    (h : IsHatSix X ∨ IsHatSeven X ∨ IsHatMTwentyTwo X ∨ IsSLThreeExc X ∨ IsSUThreeExc X ∨
      IsSUThreeTwoPow X) : IsExcShape X := by
  rcases h with h | h | h | h | h | h
  · exact isExcShape_of_isHatSix h
  · exact isExcShape_of_isHatSeven h
  · exact isExcShape_of_isHatMTwentyTwo h
  · exact isExcShape_of_isSLThreeExc h
  · exact isExcShape_of_isSUThreeExc hX h
  · exact isExcShape_of_isSUThreeExc hX (IsSUThreeTwoPow.isSUThreeExc h)

end CFSG.LocalAnalysis.GLTheoremA

end

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.LocalBalance

public theorem cat_five_types {X : Type} [Group X] (hX : CFSG.Open.IsQuasisimple X)
    (h : IsHatSix X ∨ IsHatSeven X ∨ IsHatMTwentyTwo X ∨ IsSLThreeExc X ∨ IsSUThreeExc X) :
    IsExcShape X := by
  refine isExcShape_of_types hX ?_
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end CFSG.LocalAnalysis.GLTheoremA
