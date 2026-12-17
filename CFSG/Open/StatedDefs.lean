module

public import Mathlib
public import CFSG.Blueprint.NativeSporadic
public import CFSG.Open.MatrixModelCore

public section

namespace CFSG.Open
open Matrix

inductive StatedLieTag
  | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4
  | twistedB2 | twistedG2 | twistedF4 | Tits
  deriving DecidableEq

@[expose] def StatedLieAdmissible (t : StatedLieTag) (n p f : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ f ∧
  match t with
  | .PSL => 2 ≤ n ∧ (n, p ^ f) ≠ (2, 2) ∧ (n, p ^ f) ≠ (2, 3)
  | .PSU => 3 ≤ n ∧ (n, p ^ f) ≠ (3, 2)
  | .PSp => 2 ≤ n ∧ (n, p ^ f) ≠ (2, 2)
  | .POmegaOdd => 3 ≤ n ∧ p ≠ 2
  | .POmegaPlus => 4 ≤ n
  | .POmegaMinus => 4 ≤ n
  | .G2 => n = 0 ∧ 3 ≤ p ^ f
  | .F4 | .E6 | .E7 | .E8 | .twistedE6 | .trialityD4 => n = 0
  | .twistedB2 | .twistedF4 => n = 0 ∧ p = 2 ∧ Odd f ∧ 3 ≤ f
  | .twistedG2 => n = 0 ∧ p = 3 ∧ Odd f ∧ 3 ≤ f
  | .Tits => n = 0 ∧ p = 2 ∧ f = 1

@[expose] def StatedScalars (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] :
    Subgroup (GL ι K) :=
  (Matrix.GeneralLinearGroup.scalar ι).range

instance StatedScalars.normal (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] :
    (StatedScalars ι K).Normal := by
  rw [StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  infer_instance

abbrev StatedProj {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (H : Subgroup (GL ι K)) : Type :=
  H ⧸ (StatedScalars ι K).subgroupOf H

@[expose] def StatedSL (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Subgroup.closure {A | (A : Matrix (Fin n) (Fin n) K).det = 1}

@[expose] def StatedSU (n q : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  matrix_model% CFSG.MatrixModel.unitaryCore (Fin n) K q

@[expose] def StatedSp (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  matrix_model% CFSG.MatrixModel.gramCore
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)

@[expose] def StatedOmega {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : Subgroup (GL ι K) :=
  matrix_model% ⁅CFSG.MatrixModel.isometryCore Q, CFSG.MatrixModel.isometryCore Q⁆

@[expose] def StatedQuadOdd (n : ℕ) (K : Type) [Field K] (v : Fin n ⊕ Fin n ⊕ Unit → K) : K :=
  ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr ())) ^ 2

@[expose] def StatedQuadPlus (n : ℕ) (K : Type) [Field K] (v : Fin n ⊕ Fin n → K) : K :=
  matrix_model% CFSG.MatrixModel.plusQuadCore n K v

@[expose] def StatedQuadMinus (n : ℕ) (K : Type) [Field K] (b c : K)
    (v : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) : K :=
  matrix_model% CFSG.MatrixModel.minusQuadCore (n - 1) K b c v

@[expose] def StatedClassicalModel (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ) : Prop :=
  StatedLieAdmissible t n p f ∧
  match t with
  | .PSL => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (G ≃* StatedProj (StatedSL n K))
  | .PSU => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (p ^ f) ^ 2 ∧
      Nonempty (G ≃* StatedProj (StatedSU n (p ^ f) K))
  | .PSp => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (G ≃* StatedProj (StatedSp n K))
  | .POmegaOdd => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (G ≃* StatedProj (StatedOmega (StatedQuadOdd n K)))
  | .POmegaPlus => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (G ≃* StatedProj (StatedOmega (StatedQuadPlus n K)))
  | .POmegaMinus => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      ∃ b c : K, (∀ s : K, s ^ 2 + b * s + c ≠ 0) ∧
        Nonempty (G ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c)))
  | _ => False

@[expose] def StatedCyclePerm (n : ℕ) [NeZero n] (cs : List (List ℕ)) : Equiv.Perm (Fin n) :=
  (cs.map fun c => (c.map fun i => Fin.ofNat n (i - 1)).formPerm).prod

@[expose] def StatedM11 : Subgroup (Equiv.Perm (Fin 11)) :=
  CFSG.Blueprint.NativeSporadic.M11

theorem statedM11_eq_closure_cycles :
    StatedM11 = Subgroup.closure
      {StatedCyclePerm 11 [[2, 10], [4, 11], [5, 7], [8, 9]],
        StatedCyclePerm 11 [[1, 4, 3, 8], [2, 5, 6, 9]]} := by
  unfold StatedM11 CFSG.Blueprint.NativeSporadic.M11
  congr 1

end CFSG.Open

end

namespace CFSG.Quasithin.LieOver
open CFSG.Open

public theorem lo1_two_le_of_g2 {n f : ℕ} (hadm : StatedLieAdmissible .G2 n 2 f) : 2 ≤ f := by
  have h3 : 3 ≤ 2 ^ f := hadm.2.2.2
  by_contra hc
  have hlt : f < 2 := by omega
  interval_cases f <;> norm_num at h3

end CFSG.Quasithin.LieOver

namespace CFSG.LieType.ChevTwo.AutLarge
open CFSG.Open

public theorem statedScalars_zmodTwo {ι : Type} [Fintype ι] [DecidableEq ι] :
    StatedScalars ι (ZMod 2) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  have hc : c = 1 := by revert c; decide
  rw [hc, map_one]
  exact Subgroup.one_mem _

end CFSG.LieType.ChevTwo.AutLarge

namespace CFSG.HardMathSupport.Foote.ModuleExclusions
open Matrix
open CFSG.Open
variable {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.PartTwo.Sec13.KF135Proof.FamOdd.unitary_det_of_mem_statedSU (fb : K →+* K) {n q : ℕ} (hfbq : ∀ x : K, fb x = x ^ q)
    {A : GL (Fin n) K} (hA : A ∈ StatedSU n q K) :
    (((A : Matrix (Fin n) (Fin n) K).map fb)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1) ∧
      (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  have e : (fun x : K => x ^ q) = ⇑fb := funext fun x => (hfbq x).symm
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h1, h2⟩ := hx
    rw [e] at h2
    exact ⟨h2, h1⟩
  | one => simp
  | mul x y _ _ hx hy =>
    refine ⟨?_, by simp [Matrix.det_mul, hx.2, hy.2]⟩
    rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
    calc ((y : Matrix (Fin n) (Fin n) K).map fb)ᵀ * ((x : Matrix (Fin n) (Fin n) K).map fb)ᵀ *
        (↑x * ↑y) = ((y : Matrix (Fin n) (Fin n) K).map fb)ᵀ *
          (((x : Matrix (Fin n) (Fin n) K).map fb)ᵀ * ↑x) * ↑y := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hx.1, Matrix.mul_one, hy.1]
  | inv x _ hx =>
    refine ⟨?_, by simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hx.2]⟩
    set B : Matrix (Fin n) (Fin n) K := ((x⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hB
    have h1 : (↑x : Matrix (Fin n) (Fin n) K) * B = 1 := Units.mul_inv x
    calc (B.map fb)ᵀ * B = (B.map fb)ᵀ * (((x : Matrix (Fin n) (Fin n) K).map fb)ᵀ * ↑x) * B := by
          rw [hx.1, Matrix.mul_one]
      _ = (((x : Matrix (Fin n) (Fin n) K) * B).map fb)ᵀ * (↑x * B) := by
          simp only [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h1]; simp

end CFSG.HardMathSupport.Foote.ModuleExclusions

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
variable {K : Type} [Field K]

public theorem quadMinus_smul (r : ℕ) (b c a : K) (w : Fin (r - 1) ⊕ Fin (r - 1) ⊕ Fin 2 → K) :
    StatedQuadMinus r K b c (a • w) = a ^ 2 * StatedQuadMinus r K b c w := by
  simp only [StatedQuadMinus, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum]
  have : ∀ i : Fin (r - 1), a * w (Sum.inl i) * (a * w (Sum.inr (Sum.inl i))) =
      a ^ 2 * (w (Sum.inl i) * w (Sum.inr (Sum.inl i))) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i]
  ring

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.Quasithin.A38c8
open CFSG.Blueprint

public theorem _root_.CFSG.CGT.Timmesfeld75.eleven_dvd_card_nativeM22 : 11 ∣ Nat.card ↥NativeSporadic.M22 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨g, hg, hg11, hg1⟩ : ∃ g ∈ NativeSporadic.M22, g ^ 11 = 1 ∧ g ≠ 1 := by
    refine ⟨_, Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_, ?_⟩
    · decide +kernel
    · decide +kernel
  have ho : orderOf (⟨g, hg⟩ : ↥NativeSporadic.M22) = 11 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime hg11 hg1
  rw [← ho]
  exact orderOf_dvd_natCard _

end CFSG.Quasithin.A38c8

namespace CFSG.Quasithin
open CFSG.Open
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem statedSU_scalars_le_center {m q : ℕ} :
    (StatedScalars (Fin m) F).subgroupOf (StatedSU m q F) ≤ Subgroup.center (StatedSU m q F) := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  have hzc : (z : GL (Fin m) F) ∈ Subgroup.center (GL (Fin m) F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hz
  exact Subtype.ext (Subgroup.mem_center_iff.mp hzc g)

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711c
open CFSG.Open
open scoped commutatorElement
variable {K : Type} [Field K]

public theorem statedQuadPlus_four_apply (v : Fin 4 ⊕ Fin 4 → K) :
    CFSG.Open.StatedQuadPlus 4 K v = ∑ i : Fin 4, v (Sum.inl i) * v (Sum.inr i) := rfl

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711c

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.ClassicalEA
open CFSG.Open

public theorem statedScalars_zmod_two_eq_bot' (n : ℕ) : StatedScalars (Fin n ⊕ Fin n) (ZMod 2) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨u, rfl⟩
  have hu : u = 1 := Units.ext (((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (u : ZMod 2)).resolve_left
    (Units.ne_zero u))
  rw [hu, map_one]
  exact Subgroup.one_mem _

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.ClassicalEA

namespace CFSG.LocalAnalysis.GLTheoremA.I107L
open CFSG.Open
open scoped commutatorElement
variable {K : Type} [Field K] {m : ℕ}

public theorem quad_eq_dot (w : Fin m ⊕ Fin m → K) :
    CFSG.Open.StatedQuadPlus m K w = (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) := by
  simp only [CFSG.Open.StatedQuadPlus, dotProduct, Function.comp]

end CFSG.LocalAnalysis.GLTheoremA.I107L

namespace CFSG.RankThree.GF2n.Smith81
open CFSG
open CFSG.Open
open CFSG.RankThree.GF2n

public theorem odd_card_subgroupOf_scalars_aux {K : Type} [Field K] [Finite K] {q d : ℕ}
    (hK : Nat.card K = q ^ 2) (hq : Even q) (hq0 : q ≠ 0) (H : Subgroup (GL (Fin d) K)) :
    Odd (Nat.card ((StatedScalars (Fin d) K).subgroupOf H)) := by
  by_contra hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card ((StatedScalars (Fin d) K).subgroupOf H) :=
    even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hodd)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 x.2
  have hcard : Nat.card Kˣ = q ^ 2 - 1 := by
    classical
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  have hm : x ^ (q ^ 2 - 1) = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    have hc1 : c ^ (q ^ 2 - 1) = 1 := by rw [← hcard]; exact pow_card_eq_one'
    have : ((x : H) : GL (Fin d) K) ^ (q ^ 2 - 1) = 1 := by
      rw [← hc, ← map_pow, hc1, map_one]
    simpa using this
  have hdvd : orderOf x ∣ q ^ 2 - 1 := orderOf_dvd_of_pow_eq_one hm
  rw [hx] at hdvd
  have hqq : Even (q ^ 2) := hq.pow_of_ne_zero (by norm_num)
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
  obtain ⟨r, hr⟩ := hqq
  omega

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.GF2Type.Smith1979.Case2.U43SU
open CFSG.Open
open Matrix
variable {K : Type} [Field K]

public theorem det_eq_one_of_mem_stated {n q : ℕ} {g : GL (Fin n) K} (hg : g ∈ StatedSU n q K) :
    (g : Matrix (Fin n) (Fin n) K).det = 1 := by
  have hle : StatedSU n q K ≤ (Matrix.GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker := by
    unfold StatedSU
    rw [Subgroup.closure_le]
    intro A hA
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_eq_one,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact hA.1
  have h := hle hg
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, Matrix.GeneralLinearGroup.val_det_apply] at h
  exact h

end CFSG.GF2Type.Smith1979.Case2.U43SU

namespace CFSG.RankThree.GF2n.Smith81.Smith23E1
open CFSG
open CFSG.Open
open scoped commutatorElement Matrix

public theorem statedQuadPlus_hom {K : Type} [Field K] (n : ℕ) (a : K) (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (a • v) = a ^ 2 * StatedQuadPlus n K v := by
  simp only [StatedQuadPlus, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CFSG.RankThree.GF2n.Smith81.Smith23E1

namespace CFSG.ClassicalInvolution.ModelFacts
open Matrix
open CFSG.Open
open scoped MatrixGroups

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.RankThree.GF2n.Smith81.Smith23E1.CaseASylowAb
open scoped Matrix commutatorElement
open CFSG
open CFSG.Open
variable {K : Type} [Field K]

public lemma plus_quad_eq (z : Fin 2 ⊕ Fin 2 → K) :
    StatedQuadPlus 2 K z = z (Sum.inl 0) * z (Sum.inr 0) + z (Sum.inl 1) * z (Sum.inr 1) := by
  unfold StatedQuadPlus
  simp [Fin.sum_univ_two]

end CFSG.RankThree.GF2n.Smith81.Smith23E1.CaseASylowAb

namespace CFSG.CGT.Timmesfeld75

public theorem _root_.CFSG.ComponentClassification.GSThmB.OddQuot.isSporadic_of_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {s : TauCeti.SporadicName} (h : CFSG.Blueprint.NativeSporadic.IsSporadic G s) :
    CFSG.Blueprint.NativeSporadic.IsSporadic H s := by
  obtain ⟨φ⟩ := h
  exact ⟨e.symm.trans φ⟩

end CFSG.CGT.Timmesfeld75

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open Matrix
open scoped commutatorElement

public theorem k328r3p_mem_SL {F : Type} [Field F] (M : GL (Fin 3) F)
    (h : Matrix.GeneralLinearGroup.det M = 1) : M ∈ StatedSL 3 F := by
  refine Subgroup.subset_closure ?_
  have h' := congrArg (fun u : Fˣ => (u : F)) h
  simpa [Matrix.GeneralLinearGroup.val_det_apply] using h'

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

public theorem crossExcCl_statedOmega_le (Q₀ : (ι → K) → K) :
    StatedOmega Q₀ ≤ CFSG.MatrixModel.isometryCore Q₀ := by
  have h : StatedOmega Q₀ = ⁅CFSG.MatrixModel.isometryCore Q₀, CFSG.MatrixModel.isometryCore Q₀⁆ :=
    rfl
  rw [h]
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb)
    (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG.Open

public theorem statedSU_one_eq_bot (q : ℕ) (K : Type) [Field K] :
    StatedSU 1 q K = ⊥ := by
  unfold StatedSU
  rw [eq_bot_iff, Subgroup.closure_le]
  intro A hA
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  apply Units.ext
  have hmat : (A : Matrix (Fin 1) (Fin 1) K) = 1 := by
    have hdet : (A : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 := by
      simpa [Matrix.det_fin_one] using hA.1
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simpa using hdet
  exact hmat

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Matrix
open scoped commutatorElement

public theorem uc22s2112r34q35_det_eq_one_of_mem_statedOmega {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] {Q : (ι → K) → K} {g : GL ι K} (hg : g ∈ StatedOmega Q) :
    (g : Matrix ι ι K).det = 1 := by
  have hg' : g ∈ commutator (GL ι K) :=
    (Subgroup.commutator_mono (le_top : CFSG.MatrixModel.isometryCore Q ≤ ⊤) le_top) hg
  have hdet := Group.Abelianization.commutator_le_ker Matrix.GeneralLinearGroup.det hg'
  simpa using congrArg Units.val (MonoidHom.mem_ker.mp hdet)

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open scoped commutatorElement

public theorem k328r1p_mem_C_comm {F : Type} [Field F] {z₀ g : GL (Fin 4) F}
    (hg : g ∈ StatedSL 4 F ⊓ Subgroup.centralizer {z₀}) :
    (z₀ : Matrix (Fin 4) (Fin 4) F) * g = g * z₀ := by
  have h : g * z₀ = z₀ * g := Subgroup.mem_centralizer_singleton_iff.mp hg.2
  exact (congrArg (fun x : GL (Fin 4) F => (x : Matrix (Fin 4) (Fin 4) F)) h).symm

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporCent
open CFSG.Open

public theorem statedClassicalModel_psu_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    {n p f : ℕ} (h : StatedClassicalModel B .PSU n p f) : StatedClassicalModel A .PSU n p f := by
  obtain ⟨hadm, F, hF, hFf, hc, ⟨e'⟩⟩ := h
  exact ⟨hadm, F, hF, hFf, hc, ⟨e.trans e'⟩⟩

end CFSG.LocalAnalysis.AGL81I.Section3.SporCent

namespace CFSG.StandardType.RCKRP

public theorem rckRPb2_admissible_PSL {g : ℕ} (hg : 2 ≤ g) :
    CFSG.Open.StatedLieAdmissible .PSL 2 2 g := by
  have h4 : 4 ≤ 2 ^ g := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  refine ⟨by norm_num, by omega, le_refl 2, ?_, ?_⟩
  · intro h
    have hpow : 2 ^ g = 2 := congrArg Prod.snd h
    omega
  · intro h
    have hpow : 2 ^ g = 3 := congrArg Prod.snd h
    omega

end CFSG.StandardType.RCKRP

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.Open

public theorem statedScalars_subgroupOf_card_two {F : Type} [Field F] (hF : Nat.card F = 2) (n : ℕ) :
    (StatedScalars (Fin n) F).subgroupOf (StatedSL n F) = ⊥ := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (0 : F)).1 hF
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hg
  have hc1 : c = 1 := by
    apply Units.ext
    rw [huniq c.val c.ne_zero, ← huniq 1 one_ne_zero]; rfl
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hc, hc1, map_one]
  rfl

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.LocalAnalysis.GLTheoremA.CatB

public theorem statedSL_two_eq_top (n : ℕ) :
    CFSG.Open.StatedSL n (ZMod 2) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  refine Subgroup.subset_closure ?_
  have hu : IsUnit (Matrix.det (g : Matrix (Fin n) (Fin n) (ZMod 2))) :=
    (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Matrix.det (g : Matrix (Fin n) (Fin n) (ZMod 2)))
    with h | h
  · rw [h] at hu
    exact absurd hu (by decide)
  · exact h

end CFSG.LocalAnalysis.GLTheoremA.CatB

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16h_subsingleton_statedSL_of_le_one {K : Type} [Field K] {n : ℕ} (hn : n ≤ 1) :
    Subsingleton ↥(StatedSL n K) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have : Subsingleton (Matrix (Fin 0) (Fin 0) K) := inferInstance
    have : Subsingleton (GL (Fin 0) K) :=
      Subsingleton.units_of_isUnit fun a _ => Subsingleton.elim a 1
    infer_instance
  · have hle : StatedSL 1 K ≤ ⊥ := by
      refine (Subgroup.closure_le _).2 ?_
      intro A hA
      change A = 1
      refine Units.ext (Matrix.ext fun i j => ?_)
      fin_cases i
      fin_cases j
      have hdet : (A : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 := by
        simpa [Matrix.det_fin_one] using hA
      simpa using hdet
    have hbot : StatedSL 1 K = ⊥ := le_antisymm hle bot_le
    rw [hbot]
    infer_instance

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LieType.SemisimpleCentralizers.HeldLang
open Matrix
open CFSG.Open
variable {K : Type} [Field K] {d : ℕ}

end CFSG.LieType.SemisimpleCentralizers.HeldLang

namespace CFSG.RankThree.GF2n.Smith81
variable {K : Type} [Field K] [CharP K 2]

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open Matrix
open scoped commutatorElement

public theorem k328r3p_cube_mem {F : Type} [Field F] [Fintype F] (hF : Fintype.card F = 4)
    (M : GL (Fin 3) F) : M ^ 3 ∈ StatedSL 3 F := by
  refine k328r3p_mem_SL _ ?_
  have h3 : Nat.card Fˣ = 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hF]
  have h := pow_card_eq_one' (G := Fˣ) (x := Matrix.GeneralLinearGroup.det M)
  rw [h3] at h
  rw [map_pow, h]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.ComponentClassification.CatFC.KGHS3
open Matrix
open CFSG.Open
open CFSG.MatrixModel

public theorem statedOmega_isometry {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (Q : (ι → K) → K) {A : GL ι K} (hA : A ∈ StatedOmega Q) (v : ι → K) :
    Q ((A : Matrix ι ι K) *ᵥ v) = Q v := by
  have hle : StatedOmega Q ≤ CFSG.MatrixModel.isometryCore Q := by
    change ⁅CFSG.MatrixModel.isometryCore Q, CFSG.MatrixModel.isometryCore Q⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hg₁ hg₂) (inv_mem hg₁)) (inv_mem hg₂)
  exact RankThree.GF2n.Smith81.Smith23E1.CaseASylowAb.core_isometry_prop Q (hle hA) v

end CFSG.ComponentClassification.CatFC.KGHS3

namespace CFSG.HardMathSupport.Solomon.Coordinator.VacAut

public theorem scalars_subgroupOf_le_center {n : ℕ} {F : Type} [Field F] (H : Subgroup (GL (Fin n) F)) :
    (CFSG.Open.StatedScalars (Fin n) F).subgroupOf H ≤ Subgroup.center H := by
  intro x hx
  rw [Subgroup.mem_subgroupOf] at hx
  have h1 : (x : GL (Fin n) F) ∈ Subgroup.center (GL (Fin n) F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  rw [Subgroup.mem_center_iff] at h1 ⊢
  intro g
  exact Subtype.ext (h1 g)

end CFSG.HardMathSupport.Solomon.Coordinator.VacAut

namespace CFSG.ComponentClassification.RankTwoStandard
open CFSG.Blueprint

public theorem isSporadic_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {s : TauCeti.SporadicName} (h : NativeSporadic.IsSporadic Y s) :
    NativeSporadic.IsSporadic X s :=
  Nonempty.map (e.trans ·) h

end CFSG.ComponentClassification.RankTwoStandard

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs
open CFSG.Open
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

public theorem statedScalars_eq_bot_of_card_two [Finite K] (hK : Nat.card K = 2) :
    StatedScalars ι K = ⊥ := by
  have := Monster.Existence.Compat.subsingleton_units_of_card_two hK
  refine eq_bot_iff.2 ?_
  rintro _ ⟨c, rfl⟩
  rw [Subsingleton.elim c 1, map_one]
  exact Subgroup.one_mem _

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

namespace CFSG.Quasithin.F918V3T3
open CFSG.Open
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

public theorem three_dvd_card_statedProj {H : Subgroup (GL ι K)} {g : GL ι K} (hgH : g ∈ H)
    (hg3 : g ^ 3 = 1) (hgs : g ∉ StatedScalars ι K) : 3 ∣ Nat.card (StatedProj H) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx3 : (QuotientGroup.mk (⟨g, hgH⟩ : H) : StatedProj H) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]
    congr 1
    exact Subtype.ext hg3
  have hx1 : (QuotientGroup.mk (⟨g, hgH⟩ : H) : StatedProj H) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
    exact hgs h
  rw [← orderOf_eq_prime hx3 hx1]
  exact orderOf_dvd_natCard _

end CFSG.Quasithin.F918V3T3

namespace CFSG.EvenSporadicStandard.Co2Std
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

public theorem isSporadic_quotient_of_center_eq_bot {Y : Type} [Group Y] (h : center Y = ⊥)
    {s : TauCeti.SporadicName} (hs : IsSporadic Y s) : IsSporadic (Y ⧸ center Y) s := by
  obtain ⟨e⟩ := hs
  exact ⟨((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).trans e⟩

end CFSG.EvenSporadicStandard.Co2Std
