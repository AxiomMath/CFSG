module

public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.FieldActorFixed
public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TriD4OuterAux.Two
public import CFSG.HardMathSupport.Seitz.TrialityOdd.Inner.G2Subgroup
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder
public import CFSG.LocalAnalysis.GLTheoremA.CatB.Bridges
public import CFSG.LocalAnalysis.GLTheoremA.CatB.Transport
public import CFSG.LocalAnalysis.GLTheoremA.S10.Defs
public import CFSG.LocalAnalysis.GLTheoremA.S4S.Inputs
public import CFSG.LocalAnalysis.SeitzReduction.CrossChar
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.LocalAnalysis.StandardType.ChevTwoMarking
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.LocalAnalysis.StandardType.ChevTwoMarking

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Blueprint.Chevalley (TwistTag)
open CFSG.LieType.Chevalley (graphFixedRootGroup fieldActor fieldActor_one fieldActor_mul
  ringEquiv_cube_apply_eq fixSubfield)
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open CFSG.HardMathSupport.Timmesfeld.CrossChar (exists_catEquiv_trialityD4)
open CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3 (fixSubgroupFieldActorEquiv)
open CFSG.HardMathSupport.Seitz.TrialityOdd.Inner (trialityFieldImageEquivG2)
open CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross (card_projImage_glPi_three)
open CFSG.RankThree.PartTwo.Sec4 (PiField)
open CFSG.LocalAnalysis.GLTheoremA.CatB (barAut barAut_mk barAut_pow_three conjL conjL_apply)


section Field

variable {K : Type} [Field K] [Finite K]

theorem td4g2_sigma_cube {p f : ℕ} (hK : Nat.card K = (p ^ f) ^ 3) {σ : K ≃+* K}
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : σ ^ 3 = 1 := by
  refine RingEquiv.ext fun c => ?_
  simpa [pow_succ] using ringEquiv_cube_apply_eq hK hσ c

theorem td4g2_fieldActor_pow (σ δ : K ≃+* K) (n : ℕ) :
    fieldActor (t := TwistTag.D4) σ (δ ^ n) = fieldActor (t := TwistTag.D4) σ δ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, fieldActor_one]
  | succ n ih => rw [pow_succ δ n, fieldActor_mul, ih, pow_succ (fieldActor (t := TwistTag.D4) σ δ) n]

theorem td4g2_sigma0_cube {p f : ℕ} (hK : Nat.card K = (p ^ f) ^ 3) {σ : K ≃+* K}
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : fieldActor (t := TwistTag.D4) σ σ ^ 3 = 1 := by
  rw [← td4g2_fieldActor_pow, td4g2_sigma_cube hK hσ, fieldActor_one]

theorem td4g2_frob_ne_one {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 3)
    {σ : K ≃+* K} (hσ : ∀ c, σ c = c ^ (p ^ f)) : σ ≠ 1 := by
  intro h1
  have hroot : ∀ c : K, c ^ (p ^ f) = c := fun c => by
    have := congrArg (fun τ : K ≃+* K => τ c) h1
    simpa [hσ] using this
  classical
  have := Fintype.ofFinite K
  have hQ : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hdeg : (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).natDegree = p ^ f :=
    Polynomial.natDegree_X_pow_sub_X hQ
  have hne : (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K) ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : (Finset.univ : Finset K).val ⊆
      (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).roots := by
    intro c _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hroot c, sub_self]
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at hle
  generalize p ^ f = x at hle hQ
  have h2 : 2 ≤ x := hQ
  nlinarith [Nat.mul_le_mul_left x h2, Nat.mul_le_mul_left (x * x) h2]

end Field

abbrev td4g2C (K : Type) [Field K] (σ : K ≃+* K) : Type :=
  CFSG.LieType.Chevalley.graphFixedRootGroup CFSG.Blueprint.Chevalley.TwistTag.D4 K σ.toRingHom

theorem td4g2_p_two {S : Type} [Group S] {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid)
    (e : S ≃* TauCeti.ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) (hchev : IsChevSimple 2 S) :
    q.p = 2 := by
  by_contra hne
  exact tri_odd_false hv hne e hchev

theorem td4g2_fixSub_G2 {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (q.p ^ q.exponent) ^ 3) {σ : K ≃+* K}
    (hσ : ∀ c, σ c = c ^ (q.p ^ q.exponent)) :
    Nonempty (↥(CFSG.RankThree.PartTwo.Sec4.autFix (fieldActor (t := TwistTag.D4) σ σ)) ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite (K ≃+* K) :=
    Finite.of_injective (fun e : K ≃+* K => (e : K → K)) (fun a b h => RingEquiv.ext fun x => congrFun h x)
  have hq3 : 3 ≤ q.card :=
    (TauCeti.LieTypeIndex.inStandardRange_iff _).1 ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  have hσ3 : ∀ c, σ (σ (σ c)) = c := ringEquiv_cube_apply_eq hK hσ
  have hσ3' : σ ^ 3 = 1 := td4g2_sigma_cube hK hσ
  have hσ1 : σ ≠ 1 := td4g2_frob_ne_one q.prime_p q.exponent_pos hK hσ
  have hF : Nat.card (fixSubfield σ) = q.card := by
    have hK' : Nat.card K = q.p ^ (3 * q.exponent) := by rw [hK, ← pow_mul, mul_comm]
    have hord : orderOf σ = 3 := orderOf_eq_prime hσ3' hσ1
    obtain ⟨-, hc⟩ := CFSG.RankThree.Chevalley.SteinbergBT.card_fixSubfield q.prime_p
      (by have := q.exponent_pos; omega) hK' σ
    rw [hord, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)] at hc
    rw [TauCeti.PrimePower.card_def]
    exact hc
  have hk3 : (3 : ℕ∞) ≤ ENat.card (fixSubfield σ) := by
    rw [ENat.card_eq_coe_natCard, hF]
    exact_mod_cast hq3
  have hZ := CFSG.LieType.Chevalley.center_adjointGroup_eq_bot (τ := CFSG.Blueprint.Chevalley.Tag.G2)
    (K := ↥(fixSubfield σ))
  obtain ⟨eQ⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv ↥(fixSubfield σ) hF
  have eAdj := ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm.trans eQ
  have hfix : fixSubgroup (fieldActor (t := TwistTag.D4) σ σ) =
      CFSG.RankThree.PartTwo.Sec4.autFix (fieldActor (t := TwistTag.D4) σ σ) :=
    Subgroup.ext fun _ => Iff.rfl
  rw [← hfix]
  exact ⟨(fixSubgroupFieldActorEquiv K σ hσ3).trans ((trialityFieldImageEquivG2 σ hk3).trans eAdj)⟩

theorem td4g2_fixSub_catalog {q : TauCeti.PrimePower} (hq : 2 < q.card ∧ ¬ 3 ∣ q.card)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (q.p ^ q.exponent) ^ 3) {σ : K ≃+* K}
    (hσ : ∀ c, σ c = c ^ (q.p ^ q.exponent)) :
    catalogIs ↥(CFSG.RankThree.PartTwo.Sec4.autFix (fieldActor (t := TwistTag.D4) σ σ))
      (onLie isG2Big) := by
  have hv : (TauCeti.LieTypeIndex.G2 q).Valid :=
    (TauCeti.LieTypeIndex.valid_iff _).2
      ⟨(TauCeti.LieTypeIndex.inStandardRange_iff _).2 (show 3 ≤ q.card by omega),
        by simp [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]⟩
  obtain ⟨e⟩ := td4g2_fixSub_G2 hv hK hσ
  exact ⟨TauCeti.CFSGIndex.lie ⟨.G2 q, hv⟩, hq, ⟨e⟩⟩

theorem td4g2_pgl_case_twoPart {f : ℕ} (hf : 1 ≤ f) {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (hK : Nat.card K = (2 ^ f) ^ 3) (hσ : ∀ c, σ c = c ^ 2 ^ f)
    {β : MulAut (td4g2C K σ)} (e2 : ↥(CFSG.RankThree.PartTwo.Sec4.autFix β) ≃*
      ↥(CFSG.RankThree.PartTwo.Sec4.autFix (MulAut.conj (CFSG.RankThree.PartTwo.Sec8.d4TrialityY0Elt K σ) * fieldActor (t := TwistTag.D4) σ σ))) :
    twoPart (Nat.card ↥(CFSG.RankThree.PartTwo.Sec4.autFix β)) = (2 ^ f) ^ 3 := by
  rcases Nat.even_or_odd f with hfe | hfo
  · obtain ⟨F, _, _, hF, ⟨e3⟩⟩ :=
      CFSG.RankThree.PartTwo.Sec8.kF82D4SecondCentY0Even_holds f hfe hf K σ hK hσ
    have hPi : PiField true 2 f F := ⟨Nat.prime_two, hf, hF⟩
    rw [Nat.card_congr (e2.trans e3).toEquiv, card_projImage_glPi_three hPi, mul_assoc,
      twoPart_pow_mul_odd (odd_pgl_factor (π := true) hf)]
  · obtain ⟨F, _, _, hF, ⟨e3⟩⟩ :=
      CFSG.RankThree.PartTwo.Sec8.kF82D4SecondCentY0_holds f hfo K σ hK hσ
    have hPi : PiField false 2 f F := ⟨Nat.prime_two, hf, hF⟩
    rw [Nat.card_congr (e2.trans e3).toEquiv, card_projImage_glPi_three hPi, mul_assoc,
      twoPart_pow_mul_odd (odd_pgl_factor (π := false) hf)]

end CFSG.LocalAnalysis.GLTheoremA

end
