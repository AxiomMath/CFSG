module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.K148FFacts
import CFSG.LocalAnalysis.GLTheoremA.CatA.K148FTwoGlue
import CFSG.LocalAnalysis.GLTheoremA.CatA.T266G2Holds
import CFSG.RankThree.PartTwo.Sec19.SimsC198G2
import CFSG.RankThree.PartTwo.Sec12.Hering129LG2
import CFSG.LocalAnalysis.GLTheoremA.CatA.H81A3LinCent
import CFSG.LocalAnalysis.GLTheoremA.CatA.FPCanon
import CFSG.LocalAnalysis.GLTheoremA.CatA.I112DiagL2
import CFSG.Assembly.GL83StatedBridge
import CFSG.LocalAnalysis.GLTheoremA.CatA.T123CTrans
import CFSG.RankThree.PartTwo.Sec4.Ronan148SBasic
import CFSG.LocalAnalysis.GLTheoremA.S10.CatDistinct
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19IdentLieG2
public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
public import CFSG.LocalAnalysis.GL83PartI.I_27_9_3.Component
public import CFSG.LocalAnalysis.SectionRank.OddCover.DegreeThreeSU
public import CFSG.LocalAnalysis.SeitzReduction.LinearPilotSwapParam
public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs
public import CFSG.RankThree.PartTwo.Sec15.Item156ProofType
public import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds_2
import CFSG.Shared.LieType.Steinberg.G2.Perfect
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatA.K148FTwoGlue
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import CFSG.Shared.Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K148FC1

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA.S10

theorem k148fc1_sl2_eq_one_of_commute {F : Type*} [Field F] [CharP F 2]
    {A B : Matrix.SpecialLinearGroup (Fin 2) F} (hA3 : A ^ 3 = 1) (hB2 : B ^ 2 = 1) (hB1 : B ≠ 1)
    (hAB : A * B = B * A) : A = 1 := by
  by_contra hA1
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, b, c, d, hAm⟩ : ∃ a b c d : F, (A : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  obtain ⟨e, g, h, k, hBm⟩ : ∃ e g h k : F, (B : Matrix (Fin 2) (Fin 2) F) = !![e, g; h, k] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  have hdetA : a * d - b * c = 1 := by
    have := A.2
    rw [hAm, Matrix.det_fin_two_of] at this
    exact this
  have hA3m : !![a, b; c, d] * !![a, b; c, d] * !![a, b; c, d] = 1 := by
    have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F => (X : Matrix (Fin 2) (Fin 2) F)) hA3
    simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at this
    rw [← hAm, ← this, pow_three']
  have hA1m : !![a, b; c, d] ≠ 1 := by
    intro hm
    apply hA1
    ext i j
    rw [hAm, hm, Matrix.SpecialLinearGroup.coe_one]
  have htr := CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof.trace_eq_neg_one_of_pow_three hdetA hA3m hA1m
  have hB2m : !![e, g; h, k] * !![e, g; h, k] = 1 := by
    have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F => (X : Matrix (Fin 2) (Fin 2) F)) hB2
    simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at this
    rw [← hBm, ← this, pow_two]
  have hABm : !![a, b; c, d] * !![e, g; h, k] = !![e, g; h, k] * !![a, b; c, d] := by
    have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) F => (X : Matrix (Fin 2) (Fin 2) F)) hAB
    simp only [Matrix.SpecialLinearGroup.coe_mul] at this
    rw [← hAm, ← hBm]
    exact this
  have b00 := congrFun (congrFun hB2m 0) 0
  have b01 := congrFun (congrFun hB2m 0) 1
  have b10 := congrFun (congrFun hB2m 1) 0
  have b11 := congrFun (congrFun hB2m 1) 1
  have c01 := congrFun (congrFun hABm 0) 1
  have c10 := congrFun (congrFun hABm 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at b00 b01 b10 b11 c01 c10
  have hfin : a = d → False := by
    intro had
    have : (1 : F) = 0 := by linear_combination htr + had - a * h2
    exact one_ne_zero this
  by_cases hg : g = 0
  · by_cases hh : h = 0
    · apply hB1
      subst hg hh
      have he : e = 1 := by
        have : (e - 1) ^ 2 = 0 := by linear_combination b00 + (1 - e) * h2
        exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
      have hk : k = 1 := by
        have : (k - 1) ^ 2 = 0 := by linear_combination b11 + (1 - k) * h2
        exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
      subst he hk
      ext i j
      rw [hBm, Matrix.SpecialLinearGroup.coe_one]
      fin_cases i <;> fin_cases j <;> simp
    ·
      have hke : e + k = 0 := by
        have : h * (e + k) = 0 := by linear_combination b10
        exact (mul_eq_zero.1 this).resolve_left hh
      have hke' : k = e := by linear_combination hke - e * h2
      subst hke'
      apply hfin
      have : h * (d - a) = 0 := by linear_combination c10
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hh)).symm
  ·
    have hke : e + k = 0 := by
      have : g * (e + k) = 0 := by linear_combination b01
      exact (mul_eq_zero.1 this).resolve_left hg
    have hke' : k = e := by linear_combination hke - e * h2
    subst hke'
    apply hfin
    have : g * (a - d) = 0 := by linear_combination c01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg)

theorem k148fc1_map_centralizer {A P : Type*} [Group A] [Group P] {F : Subgroup P} (e : A ≃* ↥F) (z : A) :
    (Subgroup.centralizer ({z} : Set A)).map (F.subtype.comp e.toMonoidHom) =
      F ⊓ Subgroup.centralizer ({((e z : ↥F) : P)} : Set P) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at ha
    refine ⟨(e a).2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    show ((e a : ↥F) : P) * (e z : ↥F) = (e z : ↥F) * (e a : ↥F)
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul, ha]
  · intro hx'
    obtain ⟨hxF, hx⟩ := Subgroup.mem_inf.1 hx'
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    refine ⟨e.symm ⟨x, hxF⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_, ?_⟩
    · apply e.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
      exact Subtype.ext hx
    · show ((e (e.symm ⟨x, hxF⟩) : ↥F) : P) = x
      rw [MulEquiv.apply_symm_apply]

private theorem k148fc1_layer {P : Type} [Group P] [Finite P] {X M₀ : Subgroup P} [IsSimpleGroup ↥M₀]
    (hna : ∃ a b : ↥M₀, a * b ≠ b * a) (h3 : 3 ∣ Nat.card ↥M₀) (hle : M₀ ≤ X) (hcomm : ⁅X, X⁆ ≤ M₀) :
    GLAPComponent 3 X M₀ ∧ (∀ M : Subgroup P, GLAPComponent 3 X M → M = M₀) ∧ M₀ = ⁅X, X⁆ := by
  have hnorm : (M₀.subgroupOf X).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hc : (g : P) * n * (g : P)⁻¹ * (n : P)⁻¹ ∈ M₀ := by
      have := Subgroup.commutator_mem_commutator g.2 n.2
      rw [commutatorElement_def] at this
      exact hcomm this
    have he : ((g * n * g⁻¹ : ↥X) : P) = ((g : P) * n * (g : P)⁻¹ * (n : P)⁻¹) * n := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [he]
    exact M₀.mul_mem hc hn
  have hq : CFSG.Open.IsQuasisimple ↥M₀ := HardMathSupport.Solomon.Coordinator.b3Lie_isQuasisimple_of_simple hna
  refine ⟨GL83.PiGen.glaPComponent_of_normal_simple Nat.prime_three hle hnorm hna h3,
    fun M hM => CFSG.LocalAnalysis.GLTheoremA.H81.LinA3.eq_of_glaPComponent_of_commutator_le hle hq hcomm hM,
    ?_⟩
  refine le_antisymm ?_ hcomm
  calc M₀ = ⁅M₀, M₀⁆ := (commutator_eq_of_simple hna).symm
    _ ≤ ⁅X, X⁆ := Subgroup.commutator_mono hle hle

private theorem k148fc1_not_inner {P : Type} [Group P] [Finite P] {M₀ : Subgroup P} [IsSimpleGroup ↥M₀]
    (hna : ∃ a b : ↥M₀, a * b ≠ b * a) (hO : GLAPPrimeCore 3 ↥M₀ = ⊥)
    {F : Type} [Field F] [CharP F 2] (eSLM : Matrix.SpecialLinearGroup (Fin 2) F ≃* ↥M₀)
    (ψ : ↥M₀ ≃* ↥M₀) (hψ3 : ψ ^ 3 = 1) (φ : MulAut (PQuot 3 M₀))
    (hφmk : ∀ m : ↥M₀, φ (QuotientGroup.mk m) = QuotientGroup.mk (ψ m))
    (hfix : (∀ m : ↥M₀, ψ m = m) → False)
    (s : ↥M₀) (hs2 : s ^ 2 = 1) (hs1 : s ≠ 1) (hψs : ψ s = s) :
    ¬ CFSG.RankThree.PartTwo.KFacts.IsInnerAut φ := by
  rintro ⟨y, hy⟩
  obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
  have hmk : Function.Injective (QuotientGroup.mk : ↥M₀ → PQuot 3 M₀) := by
    intro a b hab
    rw [QuotientGroup.eq, hO, Subgroup.mem_bot] at hab
    exact inv_mul_eq_one.1 hab
  have hψ : ∀ m : ↥M₀, ψ m = y' * m * y'⁻¹ := by
    intro m
    apply hmk
    rw [← hφmk, ← hy, MulAut.conj_apply]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  by_cases hy1 : y' = 1
  · apply hfix
    intro m
    rw [hψ, hy1]
    group
  · have hy3 : y' ^ 3 = 1 := by
      have hc : ∀ m : ↥M₀, y' ^ 3 * m * (y' ^ 3)⁻¹ = m := by
        intro m
        have h := congrArg (fun α : MulAut ↥M₀ => α m) hψ3
        simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h
        rw [hψ, hψ, hψ] at h
        calc y' ^ 3 * m * (y' ^ 3)⁻¹ = y' * (y' * (y' * m * y'⁻¹) * y'⁻¹) * y'⁻¹ := by
              simp only [pow_three, mul_inv_rev, mul_assoc]
          _ = m := h
      have hZ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hna
      have hmem : y' ^ 3 ∈ Subgroup.center ↥M₀ := Subgroup.mem_center_iff.2 fun m => by
        calc m * y' ^ 3 = y' ^ 3 * m * (y' ^ 3)⁻¹ * y' ^ 3 := by rw [hc m]
          _ = y' ^ 3 * m := by rw [inv_mul_cancel_right]
      rw [hZ, Subgroup.mem_bot] at hmem
      exact hmem
    have hcomm : y' * s = s * y' := by
      have h := hψ s
      rw [hψs] at h
      calc y' * s = y' * s * y'⁻¹ * y' := by group
        _ = s * y' := by rw [← h]
    apply hy1
    have hA := k148fc1_sl2_eq_one_of_commute (A := eSLM.symm y') (B := eSLM.symm s)
      (by rw [← map_pow, hy3, map_one]) (by rw [← map_pow, hs2, map_one])
      (fun h => hs1 (by rw [← eSLM.apply_symm_apply s, h, map_one]))
      (by rw [← map_mul, ← map_mul, hcomm])
    rw [← eSLM.apply_symm_apply y', hA, map_one]

private theorem k148fc1_sl2_proj {F : Type} [Field F] [Finite F] [CharP F 2] (h4 : 4 ≤ Nat.card F) :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃* StatedProj (StatedSL 2 F)) ∧
      Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃*
        CFSG.Assembly.LargeEvenProj (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F)) := by
  have := EvenBN.Common.sl2_isSimpleGroup_of_charTwo h4
  have hZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ :=
    GorensteinWalter.Helpers.center_eq_bot_of_noncommutative (SL2_not_comm F)
  let e₁ : Matrix.SpecialLinearGroup (Fin 2) F ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm
  let e₂ := e₁.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 F)
  refine ⟨⟨e₂⟩, ?_⟩
  have key : ∀ {H₁ H₂ : Subgroup (GL (Fin 2) F)}, H₁ = H₂ → Nonempty (StatedProj H₁ ≃* StatedProj H₂) := by
    intro H₁ H₂ h
    subst h
    exact ⟨MulEquiv.refl _⟩
  obtain ⟨e₃⟩ := key (CFSG.Assembly.largeEvenSLGroup_eq_statedSL (K := F) 2).symm
  exact ⟨e₂.trans e₃⟩

private theorem k148fc1_l2_card_ne {f : ℕ} (hf : 2 ≤ f) :
    (2 ^ (3 * f) * ((2 ^ (3 * f)) ^ 2 - 1) : ℕ) ≠ 60 ∧
      (2 ^ (3 * f) * ((2 ^ (3 * f)) ^ 2 - 1) : ℕ) ≠ 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
  have hodd1 : Odd ((2 ^ (3 * f)) ^ 2 - 1) :=
    odd_pow_sub_one_two_pow (by omega) (by norm_num)
  have hodd2 : Odd ((2 ^ f) ^ 2 - 1) :=
    odd_pow_sub_one_two_pow (by omega) (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num] at h
    have := (two_pow_mul_odd_eq hodd1 (by decide) h).1
    omega
  · have := (two_pow_mul_odd_eq hodd1 hodd2 h).1
    omega

section FieldAut


theorem k148fc1_fieldAut {F : Type} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m) (hF : Nat.card F = 2 ^ m)
    {Q : Type} [Group Q] [IsSimpleGroup Q] (hna : ∃ a b : Q, a * b ≠ b * a)
    (θ₀ : Q ≃* CFSG.Assembly.LargeEvenProj (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F))
    (φ : MulAut Q) (hφ3 : φ ^ 3 = 1) (hφi : ¬ CFSG.RankThree.PartTwo.KFacts.IsInnerAut φ) :
    K148FFieldAut 3 Q φ := by
  classical
  have hZ : Subgroup.center Q = ⊥ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hna
  have hQ : commutator Q = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hna
      have hc := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [← commutator_def, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
      exact hab hc
    · exact h
  let eZ : Q ⧸ Subgroup.center Q ≃* Q := (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have heZ : ∀ l : Q, eZ (QuotientGroup.mk l) = l := fun l => rfl
  let θ : Q ⧸ Subgroup.center Q ≃* CFSG.Assembly.LargeEvenProj (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F) :=
    eZ.trans θ₀
  have hθ : ∀ l : Q, θ (QuotientGroup.mk l) = θ₀ l := fun l => by
    show θ₀ (eZ (QuotientGroup.mk l)) = θ₀ l
    rw [heZ]
  let ψ : MulAut (CFSG.Assembly.LargeEvenProj (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F)) := MulAut.congr θ₀ φ
  have hψ : ∀ l : Q, ψ (θ (QuotientGroup.mk l)) = θ (QuotientGroup.mk (φ l)) := fun l => by
    rw [hθ, hθ]
    show θ₀ (φ (θ₀.symm (θ₀ l))) = θ₀ (φ l)
    rw [MulEquiv.symm_apply_apply]
  have hψ3 : ψ ^ 3 = 1 := by
    show (MulAut.congr θ₀ φ) ^ 3 = 1
    rw [← map_pow, hφ3, map_one]
  have hψI : ψ ∉ CFSG.Assembly.LargeEvenMatConjImage
      (CFSG.Assembly.LargeEvenProjMk (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F)) Set.univ := by
    intro hmem
    obtain ⟨r, hr⟩ := CFSG.LocalAnalysis.GLTheoremA.i112d_conj_of_mem_conjImage (m := m) (by omega) hF hmem
    apply hφi
    refine ⟨θ₀.symm r, MulEquiv.ext fun l => ?_⟩
    apply θ₀.injective
    have h := congrArg (fun α : MulAut (CFSG.Assembly.LargeEvenProj
      (CFSG.Assembly.LargeEvenSLGroup (Fin 2) F)) => α (θ₀ l)) hr
    simp only [MulAut.conj_apply] at h
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h]
    show θ₀ (φ (θ₀.symm (θ₀ l))) = θ₀ (φ l)
    rw [MulEquiv.symm_apply_apply]
  have hlab : CFSG.Assembly.LargeEvenInLambda2 ⟨.A, 1, m⟩ :=
    ⟨show 1 ≤ m by omega, le_rfl, fun _ => hm⟩
  have hD : CFSG.Assembly.LargeEvenRawDatum ⟨.A, 1, m⟩ fun R _ I _ => IsSimpleGroup R ∧
      (∃ a b : R, a * b ≠ b * a) ∧ ∃ θ' : Q ⧸ Subgroup.center Q ≃* R, ∃ ψ' : MulAut R,
        (∀ l : Q, ψ' (θ' (QuotientGroup.mk l)) = θ' (QuotientGroup.mk (φ l))) ∧ ψ' ∉ I ∧ ψ' ^ 3 = 1 := by
    refine (CFSG.LocalAnalysis.GLTheoremA.i112d_rawDatum_A_iff 1 m _).2 ⟨F, inferInstance, inferInstance, hF, ?_⟩
    refine ⟨θ₀.symm.isSimpleGroup, ?_, θ, ψ, hψ, hψI, hψ3⟩
    obtain ⟨a, b, hab⟩ := hna
    exact ⟨θ₀ a, θ₀ b, fun h => hab (θ₀.injective (by rw [map_mul, map_mul, h]))⟩
  have hA := CFSG.LocalAnalysis.GLTheoremA.FP.canonOddAut (p := 3) Nat.prime_three (by norm_num) hlab
    (by simp)
  have hB := CFSG.LocalAnalysis.GLTheoremA.FP.canonRawFieldConj (p := 3) Nat.prime_three (by norm_num) hlab
    (by simp)
  have hD' := hB _ (hA _ hD)
  refine ⟨hQ, ⟨.A, 1, m⟩, hlab, CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_ hD'⟩
  rintro R _ I F' ⟨⟨⟨hs, hna', θ', ψ', hψ', hψ'I, hψ'3⟩, hodd⟩, hconj⟩
  obtain ⟨u, hu, f, hf, huf⟩ := hodd hs hna' ψ' hψ'3
  have hnot : u * f ∉ I := huf ▸ hψ'I
  have hpow : (u * f) ^ 3 = 1 := huf ▸ hψ'3
  obtain ⟨f', hf', u', hu', hord, heq⟩ := hconj hs hna' u hu f hf hnot hpow
  refine ⟨hs, hna', θ', Or.inl (by simp), f', hf', u', hu', hord, ?_⟩
  intro l l' hll'
  rw [← heq, ← huf, hψ', hll']

end FieldAut

section Certified


private theorem k148fc1_g2_long {F : Type} [Field F] [Finite F] {f : ℕ} (hF : Nat.card F = 2 ^ f) (hf : 2 ≤ f)
    {z : CFSG.Blueprint.Chevalley.adjointGroup .G2 F} (hz3 : z ^ 3 = 1)
    {M : Subgroup (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)}
    (hM : GLAPComponent 3 (Subgroup.centralizer ({z} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) M)
    {n : ℕ} (hL : catalogIs (PSimple 3 M) (isL2n n)) :
    z ≠ 1 ∧ ∃ g : CFSG.Blueprint.Chevalley.adjointGroup .G2 F,
      g * z * g⁻¹ ∈ CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 F := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two (by omega) hF
  have hchar : ringChar F = 2 := ringChar.eq F 2
  have hchar3 : ringChar F ≠ 3 := by rw [hchar]; norm_num
  have h4 : 4 ≤ Nat.card F := by
    rw [hF]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hf1 : 1 ≤ f := by omega
  have h3G : ∀ a : ℕ, 3 ∣ CFSG.Open.ordG2 (2 ^ a) := fun a => by
    unfold CFSG.Open.ordG2
    exact Dvd.dvd.mul_left (three_dvd_sq_sub_one a) _
  by_cases hz1 : z = 1
  ·
    exfalso
    subst hz1
    have hXtop : Subgroup.centralizer ({(1 : CFSG.Blueprint.Chevalley.adjointGroup .G2 F)} :
        Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) = ⊤ :=
      Subgroup.ext fun x => by simp [Subgroup.mem_centralizer_singleton_iff]
    rw [hXtop] at hM
    have : IsSimpleGroup (CFSG.Blueprint.Chevalley.adjointGroup .G2 F) :=
      Quasithin.H13.isSimpleGroup_adjointGroup_G2 (by omega)
    have hN : IsSimpleGroup ↥(⊤ : Subgroup (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :=
      Subgroup.topEquiv.isSimpleGroup
    have hcardG : Nat.card ↥(⊤ : Subgroup (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) =
        CFSG.Open.ordG2 (2 ^ f) := by
      rw [Subgroup.card_top, CFSG.Timmesfeld.ExceptionalOrders.card_adjointGroup_G2, hF]
    have hPS := k148Hold_card_psimple_of_simple le_rfl (fun a _ b _ => Subgroup.mem_top _) hN
      (by rw [hcardG]; exact h3G f) hM
    rw [hcardG] at hPS
    obtain ⟨h60, hL2⟩ := k148Hold_g2_order_ne hf1
    rcases K148FTwoH.k2h_card_l2n hL with ⟨-, h⟩ | ⟨hn, h⟩
    · exact h60 (hPS.symm.trans h)
    · exact hL2 n hn (hPS.symm.trans h)
  refine ⟨hz1, ?_⟩
  obtain ⟨g, hg⟩ := CFSG.RankThree.PartTwo.Sec11.KS11Lie7Proof.g2ThreeConjSL2_holds F hchar3 h4 z hz3 hz1
  rcases hg with hS | hLg
  ·
    exfalso
    have hιinj : Function.Injective ((MulAut.conj g : MulAut (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 F →* CFSG.Blueprint.Chevalley.adjointGroup .G2 F) :=
      (MulAut.conj g).injective
    have hCmap : (Subgroup.centralizer ({z} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))).map
        ((MulAut.conj g : MulAut (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :
          CFSG.Blueprint.Chevalley.adjointGroup .G2 F →* CFSG.Blueprint.Chevalley.adjointGroup .G2 F) =
        Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :=
      t1428_map_centralizer (MulAut.conj g) z
    have hM' := (CFSG.LocalAnalysis.GLTheoremA.T123C.glaPComponent_map_iff hιinj 3 _ _).2 hM
    rw [hCmap] at hM'
    have hL' := (CFSG.LocalAnalysis.GLTheoremA.T123C.catalogIs_pSimple_map_iff hιinj 3 M _).2 hL
    have hz'3 : (g * z * g⁻¹) ^ 3 = 1 := by
      rw [show g * z * g⁻¹ = MulAut.conj g z from rfl, ← map_pow, hz3, map_one]
    have hz'1 : g * z * g⁻¹ ≠ 1 := by
      intro h
      apply hz1
      have : MulAut.conj g z = MulAut.conj g 1 := by rw [map_one]; exact h
      exact (MulAut.conj g).injective this
    obtain ⟨-, ⟨K', _, _, hK'⟩⟩ :=
      CFSG.RankThree.PartTwo.Sec12.Hering129L.g2_centralizer_threeA hchar3 h4 hS hz'3 hz'1
    obtain ⟨hq, -⟩ := CFSG.RankThree.PartTwo.Sec19.SimsC198.G2.centralizer_threeA hchar h4 hS hz'3 hz'1
    obtain ⟨ε, hcardC, hzC⟩ : ∃ ε : Bool,
        Nat.card ↥(Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) =
          (2 ^ f) ^ 3 * ((2 ^ f) ^ 2 - 1) * cond ε ((2 ^ f) ^ 3 - 1) ((2 ^ f) ^ 3 + 1) ∧
        Nat.card (Subgroup.center ↥(Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)))) = 3 := by
      rcases hK' with ⟨hK'c, hq1, ⟨e⟩⟩ | ⟨hK'c, hq2, ⟨e⟩⟩
      · refine ⟨true, ?_, ?_⟩
        · rw [Nat.card_congr e.toEquiv, CFSG.Open.StatedAPI.card_statedSL_three, hK'c, hF]
          simp only [_root_.Bool.cond_true, mul_assoc]
        · rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
          exact CFSG.Open.StatedCenterThree.card_center_statedSL_three (by rw [hK'c]; omega)
      · refine ⟨false, ?_, ?_⟩
        · rw [Nat.card_congr e.toEquiv,
            CFSG.SectionRank.OddCover.card_statedSU_three_of_card_eq_sq hK'c, hF]
          simp only [Bool.cond_false]
        · rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
          exact CFSG.Open.StatedCenterThree.card_center_statedSU_three hK'c (by omega)
    have hZ3 : IsPGroup 3 (Subgroup.center ↥(Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)))) :=
      IsPGroup.of_card (n := 1) (by rw [hzC, pow_one])
    have h3C : 3 ∣ Nat.card ↥(Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) :=
      hzC ▸ Subgroup.card_subgroup_dvd_card _
    have hPS := k148Hold_card_psimple_of_quasisimple hq hZ3 h3C hM'
    have hodd : Odd (Nat.card (Subgroup.center ↥(Subgroup.centralizer ({g * z * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))))) := by
      rw [hzC]; decide
    obtain ⟨h60, hL2⟩ := k148Hold_sl3_card_ne hf ε hcardC hodd hPS
    rcases K148FTwoH.k2h_card_l2n hL' with ⟨-, h⟩ | ⟨hn, h⟩
    · exact h60 h
    · exact hL2 n hn h
  · exact ⟨g, hLg⟩

private theorem k148fc1_g2_perfect {F : Type} [Field F] [Finite F] {f : ℕ} (hF : Nat.card F = 2 ^ f) (hf : 2 ≤ f)
    {w g : CFSG.Blueprint.Chevalley.adjointGroup .G2 F} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1)
    (hS : g * w * g⁻¹ ∈ CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2ShortSL2 F) :
    commutator ↥(Subgroup.centralizer ({w} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two (by omega) hF
  have hchar : ringChar F = 2 := ringChar.eq F 2
  have h4 : 4 ≤ Nat.card F := by
    rw [hF]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hw'3 : (g * w * g⁻¹) ^ 3 = 1 := by
    rw [show g * w * g⁻¹ = MulAut.conj g w from rfl, ← map_pow, hw3, map_one]
  have hw'1 : g * w * g⁻¹ ≠ 1 := by
    intro h
    apply hw1
    have : MulAut.conj g w = MulAut.conj g 1 := by rw [map_one]; exact h
    exact (MulAut.conj g).injective this
  obtain ⟨⟨hperf, -⟩, -⟩ := CFSG.RankThree.PartTwo.Sec19.SimsC198.G2.centralizer_threeA hchar h4 hS hw'3 hw'1
  have hCmap : (Subgroup.centralizer ({w} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))).map
      ((MulAut.conj g : MulAut (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 F →* CFSG.Blueprint.Chevalley.adjointGroup .G2 F) =
      Subgroup.centralizer ({g * w * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)) :=
    t1428_map_centralizer (MulAut.conj g) w
  let e : ↥(Subgroup.centralizer ({w} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) ≃*
      ↥(Subgroup.centralizer ({g * w * g⁻¹} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) :=
    (MulEquiv.subgroupMap (MulAut.conj g) _).trans (MulEquiv.subgroupCongr hCmap)
  have h1 : commutator ↥(Subgroup.centralizer ({g * w * g⁻¹} :
      Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F))) = ⊤ := hperf.commutator_eq_top
  have h2 := Subgroup.map_commutator (⊤ : Subgroup ↥(Subgroup.centralizer ({g * w * g⁻¹} :
      Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 F)))) ⊤ e.symm.toMonoidHom
  rw [← commutator_def, h1, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 e.symm.surjective] at h2
  rw [commutator_def]
  exact h2.symm

private theorem k148fc1_three_ne_zero (F : Type*) [Field F] [CharP F 2] : (3 : F) ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : F) = 1 := by linear_combination h2
  rw [h3]
  exact one_ne_zero

private theorem k148fc1_fusion {P : Type} [Group P] [Finite P] {f : ℕ} (hf : 2 ≤ f)
    {F : Subgroup P} (hFG2 : catalogIs ↥F (isG2n f)) {c t₀ : P} (hcF : c ∈ F) (hc3 : c ^ 3 = 1)
    {S' : Subgroup P} (hS' : GLAPComponent 3 (F ⊓ Subgroup.centralizer ({c} : Set P)) S') {n : ℕ}
    (hS'L : catalogIs (PSimple 3 S') (isL2n n))
    (ht₀F : t₀ ∈ F) (ht₀3 : t₀ ^ 3 = 1) (ht₀1 : t₀ ≠ 1)
    (ht₀np : commutator ↥(F ⊓ Subgroup.centralizer ({t₀} : Set P)) ≠ ⊤) :
    ∃ x ∈ F, c = x * t₀ * x⁻¹ := by
  classical
  obtain ⟨-, ⟨e⟩⟩ := CFSG.LocalAnalysis.GLTheoremA.T266.G2Holds.g2_adjoint_equiv hFG2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK₂ : Nat.card (GaloisField 2 f) = 2 ^ f := GaloisField.card 2 f (by omega)
  have : CharP (GaloisField 2 f) 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two (by omega) hK₂
  have hchar3 : ringChar (GaloisField 2 f) ≠ 3 := by rw [ringChar.eq (GaloisField 2 f) 2]; norm_num
  have h4 : 4 ≤ Nat.card (GaloisField 2 f) := by
    rw [hK₂]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  let ι : CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f) →* P := F.subtype.comp e.toMonoidHom
  have hιapp : ∀ a, ι a = ((e a : ↥F) : P) := fun a => rfl
  have hιinj : Function.Injective ι := F.subtype_injective.comp e.injective
  have hιrange : ι.range = F := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      rw [hιapp, MulEquiv.apply_symm_apply]
  obtain ⟨z, hz⟩ : ∃ z, z = e.symm ⟨c, hcF⟩ := ⟨_, rfl⟩
  have hιz : ι z = c := by rw [hιapp, hz, MulEquiv.apply_symm_apply]
  have hz3 : z ^ 3 = 1 := hιinj (by rw [map_pow, hιz, hc3, map_one])
  have hmapz := k148fc1_map_centralizer e z
  rw [← hιapp, hιz] at hmapz
  have hS'le : S' ≤ ι.range := hιrange ▸ hS'.1.trans inf_le_left
  obtain ⟨M, rfl⟩ : ∃ M : Subgroup (CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)),
      M.map ι = S' := ⟨_, Subgroup.map_comap_eq_self hS'le⟩
  rw [← hmapz] at hS'
  have hM := (CFSG.LocalAnalysis.GLTheoremA.T123C.glaPComponent_map_iff hιinj 3 _ _).1 hS'
  have hML := (CFSG.LocalAnalysis.GLTheoremA.T123C.catalogIs_pSimple_map_iff hιinj 3 M _).1 hS'L
  obtain ⟨hz1, g₁, hg₁⟩ := k148fc1_g2_long hK₂ hf hz3 hM hML
  obtain ⟨w, hw⟩ : ∃ w, w = e.symm ⟨t₀, ht₀F⟩ := ⟨_, rfl⟩
  have hιw : ι w = t₀ := by rw [hιapp, hw, MulEquiv.apply_symm_apply]
  have hw3 : w ^ 3 = 1 := hιinj (by rw [map_pow, hιw, ht₀3, map_one])
  have hw1 : w ≠ 1 := fun h => ht₀1 (by rw [← hιw, h, map_one])
  obtain ⟨g₂, hg₂⟩ := CFSG.RankThree.PartTwo.Sec11.KS11Lie7Proof.g2ThreeConjSL2_holds (GaloisField 2 f)
    hchar3 h4 w hw3 hw1
  rcases hg₂ with hS | hL
  ·
    exfalso
    apply ht₀np
    have hperf := k148fc1_g2_perfect hK₂ hf hw3 hw1 hS
    have hmapw := k148fc1_map_centralizer e w
    rw [← hιapp, hιw] at hmapw
    let eW : ↥(Subgroup.centralizer ({w} : Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)))) ≃*
        ↥(F ⊓ Subgroup.centralizer ({t₀} : Set P)) :=
      (Subgroup.equivMapOfInjective _ ι hιinj).trans (MulEquiv.subgroupCongr hmapw)
    have h2 := Subgroup.map_commutator (⊤ : Subgroup ↥(Subgroup.centralizer ({w} :
      Set (CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f))))) ⊤ eW.toMonoidHom
    rw [← commutator_def, hperf, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 eW.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  ·
    obtain ⟨eL⟩ := CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.nonempty_mulEquiv_g2LongSL2 (K := GaloisField 2 f)
    have hc3' : ∀ (g y : CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)), y ^ 3 = 1 →
        (g * y * g⁻¹) ^ 3 = 1 := fun g y hy => by rw [conj_pow, hy, mul_one, mul_inv_cancel]
    have hc1' : ∀ (g y : CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)), y ≠ 1 →
        g * y * g⁻¹ ≠ 1 := fun g y hy h => hy (by
          calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
            _ = 1 := by rw [h]; group)
    obtain ⟨B, hB⟩ : ∃ B, B = eL.symm ⟨g₂ * w * g₂⁻¹, hL⟩ := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' = eL.symm ⟨g₁ * z * g₁⁻¹, hg₁⟩ := ⟨_, rfl⟩
    have heB : ((eL B : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) = g₂ * w * g₂⁻¹ := by
      rw [hB, MulEquiv.apply_symm_apply]
    have heB' : ((eL B' : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) = g₁ * z * g₁⁻¹ := by
      rw [hB', MulEquiv.apply_symm_apply]
    have hpow : ∀ X : CFSG.LieType.Chevalley.SL2 (GaloisField 2 f),
        ((eL X : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
          CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) ^ 3 = 1 → X ^ 3 = 1 := by
      intro X hX
      apply eL.injective
      rw [map_pow, map_one]
      exact Subtype.ext (by rw [SubgroupClass.coe_pow]; exact hX)
    have hne : ∀ X : CFSG.LieType.Chevalley.SL2 (GaloisField 2 f),
        ((eL X : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
          CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) ≠ 1 → X ≠ 1 := by
      intro X hX h
      apply hX
      rw [h, map_one]
      rfl
    have hB3 : B ^ 3 = 1 := hpow B (by rw [heB]; exact hc3' g₂ w hw3)
    have hB1 : B ≠ 1 := hne B (by rw [heB]; exact hc1' g₂ w hw1)
    have hB'3 : B' ^ 3 = 1 := hpow B' (by rw [heB']; exact hc3' g₁ z hz3)
    have hB'1 : B' ≠ 1 := hne B' (by rw [heB']; exact hc1' g₁ z hz1)
    obtain ⟨A, hA⟩ := CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof.exists_conj_of_pow_three
      (k148fc1_three_ne_zero (GaloisField 2 f)) hB3 hB1 hB'3 hB'1
    have hhw : ((eL A : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) * (g₂ * w * g₂⁻¹) *
          ((eL A : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
            CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f))⁻¹ = g₁ * z * g₁⁻¹ := by
      rw [← heB, ← heB', ← hA, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv]
    refine ⟨ι (g₁⁻¹ * ((eL A : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
      CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) * g₂), (e _).2, ?_⟩
    have hzk : z = (g₁⁻¹ * ((eL A : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
        CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) * g₂) * w *
        (g₁⁻¹ * ((eL A : ↥(CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof.g2LongSL2 (GaloisField 2 f))) :
          CFSG.Blueprint.Chevalley.adjointGroup .G2 (GaloisField 2 f)) * g₂)⁻¹ := by
      calc z = g₁⁻¹ * (g₁ * z * g₁⁻¹) * g₁ := by group
        _ = _ := by rw [← hhw]; group
    rw [← hιz, hzk, map_mul, map_mul, map_inv, hιw]

theorem k148fc1_core {P : Type} [Group P] [Finite P] {f : ℕ} (hf : 2 ≤ f)
    (τ : MulAut P) (hτ3 : τ ^ 3 = 1)
    (hFG2 : catalogIs ↥(CFSG.RankThree.PartTwo.Sec4.autFix τ) (isG2n f))
    {S : Subgroup P} {F' : Type} [Field F'] [Finite F'] (hF' : Nat.card F' = 2 ^ (3 * f))
    (eSL : Matrix.SpecialLinearGroup (Fin 2) F' ≃* ↥S)
    {t₀ : P} (ht₀S : t₀ ∈ Subgroup.centralizer (S : Set P)) (ht₀τ : τ t₀ = t₀) (ht₀3 : t₀ ^ 3 = 1)
    (ht₀1 : t₀ ≠ 1)
    (hB : ∀ t ∈ Subgroup.centralizer (S : Set P), t ^ 3 = 1 → t ≠ 1 →
      ∀ x ∈ Subgroup.centralizer ({t} : Set P), ∀ y ∈ Subgroup.centralizer ({t} : Set P),
        x * y * x⁻¹ * y⁻¹ ∈ S)
    (c : P) (hc3 : c ^ 3 = 1) (hτc : τ c = c)
    (hS' : ∃ S' : Subgroup P, GLAPComponent 3 (CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓
        Subgroup.centralizer ({c} : Set P)) S' ∧ catalogIs (PSimple 3 S') (isL2n f)) :
    ∃ M₀ : Subgroup P, GLAPComponent 3 (Subgroup.centralizer ({c} : Set P)) M₀ ∧
      (∀ M : Subgroup P, GLAPComponent 3 (Subgroup.centralizer ({c} : Set P)) M → M = M₀) ∧
      catalogIs (PSimple 3 M₀) (isL2n (3 * f)) ∧ (∀ m ∈ M₀, τ m ∈ M₀) ∧
      ∃ φ : MulAut (PQuot 3 M₀), φ ^ 3 = 1 ∧ ¬ CFSG.RankThree.PartTwo.KFacts.IsInnerAut φ ∧
        (∀ m : M₀, ∃ m' : M₀, (m' : P) = τ⁻¹ m ∧ φ (QuotientGroup.mk m) = QuotientGroup.mk m') ∧
        K148FFieldAut 3 (PQuot 3 M₀) φ := by
  classical
  obtain ⟨S', hS'c, hS'L⟩ := hS'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F' 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two (by omega) hF'
  have h4F' : 4 ≤ Nat.card F' := by
    rw [hF']
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * f) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) F') :=
    EvenBN.Common.sl2_isSimpleGroup_of_charTwo h4F'
  have : IsSimpleGroup ↥S := eSL.symm.isSimpleGroup
  have hSna : ∃ a b : ↥S, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := SL2_not_comm F'
    exact ⟨eSL a, eSL b, fun h => hab (eSL.injective (by rw [map_mul, map_mul, h]))⟩
  have hcardS : Nat.card ↥S = 2 ^ (3 * f) * ((2 ^ (3 * f)) ^ 2 - 1) := by
    rw [← Nat.card_congr eSL.toEquiv,
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq (by norm_num), hF',
      show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton]
    norm_num
  have ht₀nS : t₀ ∉ S := by
    intro hmem
    have hZ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hSna
    have hc : (⟨t₀, hmem⟩ : ↥S) ∈ Subgroup.center ↥S := Subgroup.mem_center_iff.2 fun s =>
      Subtype.ext (Subgroup.mem_centralizer_iff.1 ht₀S s s.2)
    rw [hZ, Subgroup.mem_bot] at hc
    exact ht₀1 (congrArg Subtype.val hc)
  have hcommt : ⁅Subgroup.centralizer ({t₀} : Set P), Subgroup.centralizer ({t₀} : Set P)⁆ ≤ S :=
    Subgroup.commutator_le.2 fun x hx y hy => by
      rw [commutatorElement_def]
      exact hB t₀ ht₀S ht₀3 ht₀1 x hx y hy
  have ht₀np : commutator ↥(CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓ Subgroup.centralizer ({t₀} : Set P)) ≠ ⊤ := by
    intro htop
    apply ht₀nS
    have hmem : t₀ ∈ CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓ Subgroup.centralizer ({t₀} : Set P) :=
      ⟨CFSG.RankThree.PartTwo.Sec4.mem_autFix.2 ht₀τ, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
    have h1 : (⟨t₀, hmem⟩ : ↥(CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓
        Subgroup.centralizer ({t₀} : Set P))) ∈
        commutator ↥(CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓ Subgroup.centralizer ({t₀} : Set P)) :=
      htop ▸ Subgroup.mem_top _
    have h2 := Subgroup.mem_map_of_mem (CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓
      Subgroup.centralizer ({t₀} : Set P)).subtype h1
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
    exact hcommt (Subgroup.commutator_mono inf_le_right inf_le_right h2)
  obtain ⟨x, -, hcx⟩ := k148fc1_fusion hf hFG2 (CFSG.RankThree.PartTwo.Sec4.mem_autFix.2 hτc) hc3 hS'c hS'L
    (CFSG.RankThree.PartTwo.Sec4.mem_autFix.2 ht₀τ) ht₀3 ht₀1 ht₀np
  have hCc : (Subgroup.centralizer ({t₀} : Set P)).map ((MulAut.conj x : MulAut P) : P →* P) =
      Subgroup.centralizer ({c} : Set P) := by
    rw [t1428_map_centralizer (MulAut.conj x) t₀,
      MulAut.conj_apply, ← hcx]
  have hSle : S ≤ Subgroup.centralizer ({t₀} : Set P) := fun s hs =>
    Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_iff.1 ht₀S s hs)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Subgroup P, M₀ = S.map ((MulAut.conj x : MulAut P) : P →* P) := ⟨_, rfl⟩
  have hM₀le : M₀ ≤ Subgroup.centralizer ({c} : Set P) := by
    rw [hM₀, ← hCc]
    exact Subgroup.map_mono hSle
  have hcommc : ⁅Subgroup.centralizer ({c} : Set P), Subgroup.centralizer ({c} : Set P)⁆ ≤ M₀ := by
    rw [hM₀, ← hCc, ← Subgroup.map_commutator]
    exact Subgroup.map_mono hcommt
  let eM : ↥S ≃* ↥M₀ := (MulEquiv.subgroupMap (MulAut.conj x) S).trans (MulEquiv.subgroupCongr hM₀.symm)
  have : IsSimpleGroup ↥M₀ := eM.symm.isSimpleGroup
  have hM₀na : ∃ a b : ↥M₀, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hSna
    exact ⟨eM a, eM b, fun h => hab (eM.injective (by rw [map_mul, map_mul, h]))⟩
  have hcardM₀ : Nat.card ↥M₀ = 2 ^ (3 * f) * ((2 ^ (3 * f)) ^ 2 - 1) := by
    rw [← Nat.card_congr eM.toEquiv, hcardS]
  have h3M₀ : 3 ∣ Nat.card ↥M₀ := by
    rw [hcardM₀]
    exact Dvd.dvd.mul_left (three_dvd_sq_sub_one _) _
  obtain ⟨hM₀comp, hM₀uniq, hM₀eq⟩ := k148fc1_layer hM₀na h3M₀ hM₀le hcommc
  have hO : GLAPPrimeCore 3 ↥M₀ = ⊥ := CFSG.LocalAnalysis.GLTheoremA.K148FTwo.gLAPPrimeCore_eq_bot_of_simple ↥M₀ h3M₀
  have hZM₀ : Subgroup.center ↥M₀ = ⊥ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hM₀na
  have hαM : ∀ α : MulAut P, α c = c → ∀ m ∈ M₀, α m ∈ M₀ := by
    intro α hα m hm
    have hXα : (Subgroup.centralizer ({c} : Set P)).map (α : P →* P) ≤ Subgroup.centralizer ({c} : Set P) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hy
      rw [Subgroup.mem_centralizer_singleton_iff]
      show α y * c = c * α y
      calc α y * c = α y * α c := by rw [hα]
        _ = α (y * c) := (map_mul α y c).symm
        _ = α (c * y) := by rw [hy]
        _ = α c * α y := map_mul α c y
        _ = c * α y := by rw [hα]
    have hmap : (⁅Subgroup.centralizer ({c} : Set P), Subgroup.centralizer ({c} : Set P)⁆).map (α : P →* P) ≤
        ⁅Subgroup.centralizer ({c} : Set P), Subgroup.centralizer ({c} : Set P)⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono hXα hXα
    rw [hM₀eq] at hm ⊢
    exact hmap (Subgroup.mem_map_of_mem _ hm)
  have hτM : ∀ m ∈ M₀, τ m ∈ M₀ := hαM τ hτc
  have hτiM : ∀ m ∈ M₀, τ⁻¹ m ∈ M₀ := hαM τ⁻¹ (by
    calc τ⁻¹ c = τ⁻¹ (τ c) := by rw [hτc]
      _ = c := MulAut.inv_apply_self P τ c)
  let ψ : ↥M₀ ≃* ↥M₀ :=
    { toFun := fun m => ⟨τ⁻¹ m, hτiM m m.2⟩
      invFun := fun m => ⟨τ m, hτM m m.2⟩
      left_inv := fun m => Subtype.ext (MulAut.apply_inv_self P τ m)
      right_inv := fun m => Subtype.ext (MulAut.inv_apply_self P τ m)
      map_mul' := fun a b => Subtype.ext (map_mul τ⁻¹ (a : P) b) }
  have hψapp : ∀ m : ↥M₀, ((ψ m : ↥M₀) : P) = τ⁻¹ m := fun m => rfl
  have hψ3 : ψ ^ 3 = 1 := by
    refine MulEquiv.ext fun m => Subtype.ext ?_
    have h := congrArg (fun α : MulAut P => α (m : P)) (show τ⁻¹ ^ 3 = 1 by rw [inv_pow, hτ3, inv_one])
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h ⊢
    rw [hψapp, hψapp, hψapp]
    exact h
  let φ : MulAut (PQuot 3 M₀) :=
    QuotientGroup.congr (GLAPPrimeCore 3 ↥M₀) (GLAPPrimeCore 3 ↥M₀) ψ (by rw [hO, Subgroup.map_bot])
  have hφmk : ∀ m : ↥M₀, φ (QuotientGroup.mk m) = QuotientGroup.mk (ψ m) := fun m =>
    QuotientGroup.congr_mk _ _ _ _ m
  have hφ3 : φ ^ 3 = 1 := by
    refine MulEquiv.ext fun q => ?_
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    have h := congrArg (fun α : MulAut ↥M₀ => α m) hψ3
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h ⊢
    rw [hφmk, hφmk, hφmk, h]
  have hS'X : S' ≤ Subgroup.centralizer ({c} : Set P) := hS'c.1.trans inf_le_right
  have hS'F : ∀ s ∈ S', τ s = s := fun s hs =>
    CFSG.RankThree.PartTwo.Sec4.mem_autFix.1 ((hS'c.1.trans inf_le_left) hs)
  have hS'M₀ : S' ≤ M₀ := by
    rw [← CFSG.LocalAnalysis.GLTheoremB.glaPComponent_perfect hS'c]
    exact (Subgroup.commutator_mono hS'X hS'X).trans hcommc
  have hS'even : 2 ∣ Nat.card ↥S' := by
    have hdvd : Nat.card (PSimple 3 S') ∣ Nat.card ↥S' :=
      (Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_quotient_dvd_card _)
    refine dvd_trans ?_ hdvd
    rcases K148FTwoH.k2h_card_l2n hS'L with ⟨-, h⟩ | ⟨hn, h⟩
    · rw [h]; norm_num
    · rw [h]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := ↥S') 2 hS'even
  have hs2 : s ^ 2 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hs
    exact absurd hs (by norm_num)
  have hfix : (∀ m : ↥M₀, ψ m = m) → False := by
    intro hid
    have hM₀F : M₀ ≤ CFSG.RankThree.PartTwo.Sec4.autFix τ ⊓ Subgroup.centralizer ({c} : Set P) := by
      intro m hm
      refine ⟨CFSG.RankThree.PartTwo.Sec4.mem_autFix.2 ?_, hM₀le hm⟩
      have h := congrArg Subtype.val (hid ⟨m, hm⟩)
      rw [hψapp] at h
      calc τ m = τ (τ⁻¹ m) := by rw [h]
        _ = m := MulAut.apply_inv_self P τ m
    have hsub := CFSG.LocalAnalysis.GLTheoremA.K148FTwo.isSubnormal_inf M₀ hS'c.2.1
    rw [inf_eq_left.2 hS'M₀, inf_eq_right.2 hM₀F] at hsub
    rcases CFSG.LocalAnalysis.GLTheoremA.K148FTwo.subnormal_eq_bot_or_top_of_simple M₀ hsub rfl with h0 | h1
    · rw [h0, Subgroup.card_bot] at hS'even
      norm_num at hS'even
    · subst h1
      obtain ⟨eP⟩ := CFSG.LocalAnalysis.GLTheoremA.K148FTwo.psimple_nonempty_mulEquiv S' hO hZM₀
      rw [← Nat.card_congr eP.toEquiv] at hcardM₀
      obtain ⟨h60, hL2⟩ := k148fc1_l2_card_ne hf
      rcases K148FTwoH.k2h_card_l2n hS'L with ⟨-, h⟩ | ⟨-, h⟩
      · exact h60 (hcardM₀.symm.trans h)
      · exact hL2 (hcardM₀.symm.trans h)
  have hφi : ¬ CFSG.RankThree.PartTwo.KFacts.IsInnerAut φ :=
    k148fc1_not_inner hM₀na hO (eSL.trans eM) ψ hψ3 φ hφmk hfix ⟨s, hS'M₀ s.2⟩
      (Subtype.ext (by simpa using congrArg Subtype.val hs2))
      (fun h => hs1 (Subtype.ext (by simpa using congrArg Subtype.val h)))
      (Subtype.ext (by
        rw [hψapp]
        calc τ⁻¹ (s : P) = τ⁻¹ (τ s) := by rw [hS'F s s.2]
          _ = s := MulAut.inv_apply_self P τ s))
  obtain ⟨⟨eSt⟩, ⟨eLE⟩⟩ := k148fc1_sl2_proj (F := F') h4F'
  let eP : PQuot 3 M₀ ≃* ↥M₀ := (QuotientGroup.quotientMulEquivOfEq hO).trans QuotientGroup.quotientBot
  obtain ⟨ePS⟩ := CFSG.LocalAnalysis.GLTheoremA.K148FTwo.psimple_nonempty_mulEquiv M₀ hO hZM₀
  have hcat : catalogIs (PSimple 3 M₀) (isL2n (3 * f)) :=
    CFSG.LocalAnalysis.GLTheoremA.l2c_catalog_of_iso (by omega) hF'
      (ePS.trans (eM.symm.trans (eSL.symm.trans eSt)))
  have : IsSimpleGroup (PQuot 3 M₀) := eP.isSimpleGroup
  have hQna : ∃ a b : PQuot 3 M₀, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hM₀na
    exact ⟨eP.symm a, eP.symm b, fun h => hab (eP.symm.injective (by rw [map_mul, map_mul, h]))⟩
  have hFA : K148FFieldAut 3 (PQuot 3 M₀) φ :=
    k148fc1_fieldAut (m := 3 * f) (by omega) hF' hQna (eP.trans (eM.symm.trans (eSL.symm.trans eLE)))
      φ hφ3 hφi
  exact ⟨M₀, hM₀comp, hM₀uniq, hcat, hτM, φ, hφ3, hφi, fun m => ⟨ψ m, hψapp m, hφmk m⟩, hFA⟩

end Certified

end CFSG.LocalAnalysis.GLTheoremA.K148FC1

end
