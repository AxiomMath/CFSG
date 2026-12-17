module

public import CFSG.Assembly.InCatalog
public import CFSG.Open.StatedDefs

public section

namespace CFSG.Assembly.LowTwoRank

export CFSG.Open (StatedLieTag StatedLieTag.PSL StatedLieTag.PSU StatedLieTag.PSp
  StatedLieTag.POmegaOdd StatedLieTag.POmegaPlus StatedLieTag.POmegaMinus StatedLieTag.G2
  StatedLieTag.F4 StatedLieTag.E6 StatedLieTag.E7 StatedLieTag.E8 StatedLieTag.twistedE6
  StatedLieTag.trialityD4 StatedLieTag.twistedB2 StatedLieTag.twistedG2 StatedLieTag.twistedF4
  StatedLieTag.Tits StatedLieAdmissible StatedScalars StatedScalars.normal StatedProj StatedSL
  StatedSU StatedSp StatedOmega StatedQuadOdd StatedQuadPlus StatedQuadMinus StatedClassicalModel
  StatedCyclePerm StatedM11)

end CFSG.Assembly.LowTwoRank

end

namespace CFSG.Quasithin

public theorem scalar_mem_statedSL1515e {K : Type} [Field K] (ω : Kˣ) (h : ω ^ 3 = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin 3) ω ∈ CFSG.Assembly.LowTwoRank.StatedSL 3 K := by
  refine Subgroup.subset_closure ?_
  show (((Matrix.GeneralLinearGroup.scalar (Fin 3) ω : GL (Fin 3) K)) :
    Matrix (Fin 3) (Fin 3) K).det = 1
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal]
  simpa [Finset.prod_const] using congrArg Units.val h

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.A6.A6L76Q

public theorem _root_.CFSG.ASVolI.burnsideB4h_StatedSL : CFSG.Assembly.LowTwoRank.StatedSL 4 (ZMod 2) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  apply Subgroup.subset_closure
  have h1 : Matrix.GeneralLinearGroup.det g = 1 := Subsingleton.elim _ _
  have h2 := congrArg (fun u : (ZMod 2)ˣ => (u : ZMod 2)) h1
  simpa using h2

end CFSG.Quasithin.H13.A6.A6L76Q

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.Assembly.LowTwoRank
open Matrix
variable {F : Type} [Field F]

public theorem coe_statedSp_pow_three {x : StatedSp 2 F} (hx3 : x ^ 3 = 1) :
    ((x : GL (Fin 2 ⊕ Fin 2) F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) ^ 3 = 1 := by
  have h := congrArg (fun y : StatedSp 2 F =>
    ((y : GL (Fin 2 ⊕ Fin 2) F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)) hx3
  simpa using h

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.StandardType.SLRest
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open Matrix

public theorem _root_.CFSG.AGLEmbedding.ToralCensus.card_statedProj_dvd_card_gl {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (H : Subgroup (GL ι K)) : Nat.card (StatedProj H) ∣ Nat.card (GL ι K) :=
  (Dvd.intro _ (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm).trans
    (Subgroup.card_subgroup_dvd_card H)

end CFSG.StandardType.SLRest

namespace CFSG.Quasithin.H13.A6.L2Om
open CFSG.Open
open Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.Quasithin.S146zU.UD1.matrix_ne_one {g : ↥(CFSG.Assembly.LowTwoRank.StatedSL 2 K)} (hg : g ≠ 1) :
    ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ≠ 1 := fun h =>
  hg (Subtype.ext (Units.ext h))

end CFSG.Quasithin.H13.A6.L2Om

namespace CFSG.ComponentClassification.QuaternionComponent.FieldTransport
open Matrix
open CFSG.Assembly.LowTwoRank
variable {K : Type} {L : Type} [Field K] [Field L]

public theorem _root_.CFSG.Blueprint.EvenSource.statedQuadOdd_map (σ : K ≃+* L) (n : ℕ) (v : Fin n ⊕ Fin n ⊕ Unit → K) :
    StatedQuadOdd n L (σ ∘ v) = σ (StatedQuadOdd n K v) := by
  simp [StatedQuadOdd, map_sum, map_add, map_mul, map_pow]

end CFSG.ComponentClassification.QuaternionComponent.FieldTransport

namespace CFSG.Quasithin.G11.SzG11S.Two.Om4
open CFSG.Assembly.LowTwoRank
open Matrix
open LinearMap (BilinForm)

public theorem isometry_of_mem_omega {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) {g : GL ι K} (hg : g ∈ StatedOmega Q) (v : ι → K) :
    Q ((g : Matrix ι ι K) *ᵥ v) = Q v := by
  let Iso : Subgroup (GL ι K) :=
    { carrier := {A | ∀ v, Q ((A : Matrix ι ι K) *ᵥ v) = Q v}
      one_mem' := fun v => by simp
      mul_mem' := fun {A B} hA hB v => by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
      inv_mem' := fun {A} hA v => by
        have h := hA (((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v)
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at h
        exact h.symm }
  have hS : Subgroup.closure {A : GL ι K | ∀ v, Q ((A : Matrix ι ι K) *ᵥ v) = Q v} ≤ Iso :=
    (Subgroup.closure_le Iso).2 (fun A hA => hA)
  have hΩ : StatedOmega Q ≤ Iso := by
    unfold StatedOmega
    refine (Subgroup.commutator_mono hS hS).trans ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact Iso.mul_mem (Iso.mul_mem (Iso.mul_mem ha hb) (Iso.inv_mem ha)) (Iso.inv_mem hb)
  exact hΩ hg v

end CFSG.Quasithin.G11.SzG11S.Two.Om4

namespace CFSG.StandardType.ClassicalPosition
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.StandardType

public lemma fepome_statedClassicalModel_congr
    {H G : Type} [Group H] [Group G] (ξ : H ≃* G)
    (t : StatedLieTag) (n p f : ℕ)
    (h : CFSG.Open.StatedClassicalModel H t n p f) :
    CFSG.Open.StatedClassicalModel G t n p f := by
  cases t <;> simp only [CFSG.Open.StatedClassicalModel] at h ⊢
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, ⟨ξ.symm.trans φ⟩⟩
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, ⟨ξ.symm.trans φ⟩⟩
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, ⟨ξ.symm.trans φ⟩⟩
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, ⟨ξ.symm.trans φ⟩⟩
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, ⟨ξ.symm.trans φ⟩⟩
  · rcases h with ⟨hadm, K, hfld, hfin, hcard, b, c, hbc, ⟨φ⟩⟩
    exact ⟨hadm, K, hfld, hfin, hcard, b, c, hbc, ⟨ξ.symm.trans φ⟩⟩
  all_goals exact h.2.elim

end CFSG.StandardType.ClassicalPosition

namespace CFSG.RankThree.PartOne.Q1327T
open Matrix
open CFSG
open CFSG.RankThree.PartOne
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial

public theorem conj_mem_scalars_iff {K : Type} [Field K] {n : ℕ} (P y : GL (Fin n) K) :
    P * y * P⁻¹ ∈ StatedScalars (Fin n) K ↔ y ∈ StatedScalars (Fin n) K := by
  constructor
  · intro h
    have := (StatedScalars.normal (Fin n) K).conj_mem _ h P⁻¹
    simpa [mul_assoc] using this
  · intro h
    exact (StatedScalars.normal (Fin n) K).conj_mem _ h P

end CFSG.RankThree.PartOne.Q1327T

namespace CFSG.ClassicalInvolution.Q3.Q3V
open CFSG.Assembly.LowTwoRank

public theorem statedLieAdmissible_psp_rank {n : ℕ} (hn : 2 ≤ n) : StatedLieAdmissible .PSp n 3 1 :=
  ⟨Nat.prime_three, le_rfl, hn, fun h => by simpa using congrArg Prod.snd h⟩

end CFSG.ClassicalInvolution.Q3.Q3V

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Blueprint
open CFSG.RankThree.PartOne
open CFSG.Assembly.LowTwoRank (StatedLieTag StatedLieAdmissible StatedClassicalModel)

public theorem statedClassicalModel_psu_quot {K : Type} [Group K] (hZ : Subgroup.center K = ⊥)
    {n p f : ℕ} (h : StatedClassicalModel K .PSU n p f) :
    StatedClassicalModel (K ⧸ Subgroup.center K) .PSU n p f := by
  obtain ⟨hadm, F, i1, i2, hF, ⟨e⟩⟩ := h
  refine ⟨hadm, F, i1, i2, hF, ?_⟩
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).trans e⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Blueprint
open CFSG.RankThree.PartOne
open CFSG.Assembly.LowTwoRank (StatedLieTag StatedLieAdmissible StatedClassicalModel)

public theorem statedClassicalModel_psl_quot {K : Type} [Group K] (hZ : Subgroup.center K = ⊥)
    {n p f : ℕ} (h : StatedClassicalModel K .PSL n p f) :
    StatedClassicalModel (K ⧸ Subgroup.center K) .PSL n p f := by
  obtain ⟨hadm, F, i1, i2, hF, ⟨e⟩⟩ := h
  refine ⟨hadm, F, i1, i2, hF, ?_⟩
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).trans e⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.ClassicalInvolution.Q3.Q3T8.Asc77.C22G.PsuPair
open CFSG
open CFSG.Open hiding StatedLieTag StatedLieAdmissible
open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalInvolution
open scoped MatrixGroups commutatorElement
set_option autoImplicit false
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3T8.Asc77.C22G.admissible_psu4_three : StatedLieAdmissible .PSU 4 3 1 :=
  ⟨Fact.out, Nat.one_pos, by norm_num, by simp⟩

end CFSG.ClassicalInvolution.Q3.Q3T8.Asc77.C22G.PsuPair

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Assembly.LowTwoRank
open Matrix
variable {K : Type} [Field K]

public theorem mk_eq_one_iff_mem_statedScalars {w : GL (Fin 3) K} :
    ProjGenLinGroup.mk w = 1 ↔ w ∈ StatedScalars (Fin 3) K := by
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  rfl

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.ComponentClassification.RankTwoClassical
open Subgroup
open CFSG.Assembly.LowTwoRank
open scoped Matrix
variable {K : Type} [Field K] {n : ℕ}

public theorem gram_of_mem_statedSp {N : GL (Fin n ⊕ Fin n) K} (hN : N ∈ StatedSp n K) :
    (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * Matrix.fromBlocks 0 1 (-1) 0 *
      (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = Matrix.fromBlocks 0 1 (-1) 0 := by
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0
  let S : Subgroup (GL (Fin n ⊕ Fin n) K) :=
    { carrier := {X | (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * J *
        (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = J}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Units.val_mul, Matrix.transpose_mul]
        calc (b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ *
              (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * J *
              ((a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * b) =
            (b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ *
              ((a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * J *
                (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) *
              (b : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by noncomm_ring
          _ = J := by rw [ha, hb]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 : (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
            ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 :=
          Units.mul_inv a
        calc ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * J *
              ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
            ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ *
              ((a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * J *
                (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) *
              ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
              rw [ha]
          _ = ((a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
                ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ * J *
              ((a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
                ((a⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) := by
            rw [Matrix.transpose_mul]; noncomm_ring
          _ = J := by rw [h1, Matrix.transpose_one, one_mul, mul_one] }
  have hle : StatedSp n K ≤ S := (Subgroup.closure_le _).mpr fun X hX => hX
  exact hle hN

end CFSG.ComponentClassification.RankTwoClassical

namespace CFSG.ComponentClassification.GS82PumpInputs.P4
open CFSG
open Subgroup
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

public theorem eq_of_mem_statedScalars {n : ℕ} [NeZero n] {F : Type} [Field F]
    {H : Subgroup (GL (Fin n) F)} {x y : ↥H} (hx : x ∈ (StatedScalars (Fin n) F).subgroupOf H)
    (hy : y ∈ (StatedScalars (Fin n) F).subgroupOf H) (hxx : x * x = 1) (hyy : y * y = 1)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  have key : ∀ u : ↥H, u ∈ (StatedScalars (Fin n) F).subgroupOf H → u * u = 1 → u ≠ 1 →
      (u : GL (Fin n) F) = Matrix.GeneralLinearGroup.scalar (Fin n) (-1) := by
    intro u hu huu hu1
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hu
    have hc' : (c : F) * (c : F) = 1 := by
      have h1 : ((Matrix.GeneralLinearGroup.scalar (Fin n) (c * c) : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) 0 0 = 1 := by
        rw [map_mul, hc, ← Subgroup.coe_mul, huu, Subgroup.coe_one, Units.val_one,
          Matrix.one_apply_eq]
      simpa [Matrix.GeneralLinearGroup.coe_scalar] using h1
    rcases mul_self_eq_one_iff.mp hc' with h1 | h1
    · exfalso
      apply hu1
      apply Subtype.ext
      rw [← hc, Subgroup.coe_one, show c = 1 from Units.ext h1, map_one]
    · rw [← hc, show c = -1 from Units.ext (by simpa using h1)]
  exact Subtype.ext ((key x hx hxx hx1).trans (key y hy hyy hy1).symm)

end CFSG.ComponentClassification.GS82PumpInputs.P4

namespace CFSG.ClassicalInvolution.Q3.Q3Z
open CFSG.ClassicalInvolution
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

public theorem admissible_psp_two_three : StatedLieAdmissible .PSp 2 3 1 :=
  ⟨Nat.prime_three, le_rfl, le_rfl, by decide⟩

end CFSG.ClassicalInvolution.Q3.Q3Z

namespace CFSG.OddStandard.SmallF3.Omega
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint

public theorem aux_admissible_plus : StatedLieAdmissible .POmegaPlus 4 3 1 := by
  unfold StatedLieAdmissible; decide

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LieType.Steinberg
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.ClassicalGroups.Orthogonal
open scoped Matrix
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K] {Q₀ : (σ → K) → K}

public theorem preserves_of_mem_statedOmega {A : GL σ K} (hA : A ∈ StatedOmega Q₀) (v : σ → K) :
    Q₀ ((A : Matrix σ σ K) *ᵥ v) = Q₀ v := by
  set H := Subgroup.closure {A : GL σ K | ∀ v, Q₀ ((A : Matrix σ σ K) *ᵥ v) = Q₀ v}
  have hle : StatedOmega Q₀ ≤ H := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  have key : ∀ B ∈ H, ∀ v, Q₀ ((B : Matrix σ σ K) *ᵥ v) = Q₀ v := by
    intro B hB
    induction hB using Subgroup.closure_induction with
    | mem B hB => exact hB
    | one => simp
    | mul B C _ _ hB hC =>
      intro v
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hB, hC]
    | inv B _ hB =>
      intro v
      have h := hB ((B⁻¹ : GL σ K) *ᵥ v)
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec, eq_comm] at h
  exact key A (hle hA) v

end CFSG.LieType.Steinberg

namespace CFSG.AGLEmbedding.BlockCyc
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LinearGroups.UnitaryThreeOverNine
variable {K : Type} [Field K]

public theorem ext_statedSU {a b : StatedSU 3 3 K}
    (h : ((a : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = ((b : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K)) : a = b :=
  Subtype.ext (Units.ext h)

end CFSG.AGLEmbedding.BlockCyc

namespace CFSG.QuasithinUnique.Vol2Native.L239.U33
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.LinearGroups.UnitaryThreeOverNine
variable {F : Type} [Field F]

public theorem _root_.CFSG.AGLEmbedding.BlockCyc.coe_statedSU_mul (g g' : StatedSU 3 3 F) :
    (((g * g' : StatedSU 3 3 F) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
        ((g' : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) :=
  rfl

end CFSG.QuasithinUnique.Vol2Native.L239.U33

namespace CFSG.Quasithin.H13.Sec526
open CFSG.QuasithinUnique
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank

public theorem adm_psl3 {f : ℕ} (hf : 1 ≤ f) : StatedLieAdmissible .PSL 3 2 f :=
  ⟨Nat.prime_two, hf, by norm_num, by simp, by simp⟩

end CFSG.Quasithin.H13.Sec526

namespace CFSG.EvenSmallLie.Child3.SelK3Classical
open Subgroup
open Matrix
open CFSG.Assembly.LowTwoRank
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

public theorem offDiag_eq_zero_of_mem_statedScalars {M : GL ι K} (hM : M ∈ StatedScalars ι K)
    {i j : ι} (hij : i ≠ j) : (M : Matrix ι ι K) i j = 0 := by
  obtain ⟨c, rfl⟩ := hM
  simp [Matrix.scalar_apply, hij]

end CFSG.EvenSmallLie.Child3.SelK3Classical

namespace CFSG.HardMathSupport.Curtis.Coordinator
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank
open scoped Matrix commutatorElement

public theorem conj_mem_statedSL {F : Type} [Field F] (a : GL (Fin 3) F) {γ : GL (Fin 3) F}
    (hγ : γ ∈ StatedSL 3 F) : a * γ * a⁻¹ ∈ StatedSL 3 F := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    refine Subgroup.subset_closure ?_
    have h : (x : Matrix (Fin 3) (Fin 3) F).det = 1 := hx
    show ((a * x * a⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F).det = 1
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv,
      mul_comm (Matrix.GeneralLinearGroup.det a), mul_assoc, mul_inv_cancel, mul_one,
      Matrix.GeneralLinearGroup.val_det_apply, h]
  | one => simp
  | mul x y _ _ hx hy =>
    have : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
    rw [this]
    exact Subgroup.inv_mem _ hx

end CFSG.HardMathSupport.Curtis.Coordinator

namespace CFSG.Quasithin.Vol2.Ch11.SecA.BK11
open CFSG.Assembly.LowTwoRank
variable {K : Type} [Field K]

public theorem scalars_le_center (H : Subgroup (GL (Fin 3) K)) :
    (StatedScalars (Fin 3) K).subgroupOf H ≤ Subgroup.center ↥H := by
  intro z hz
  rw [Subgroup.mem_subgroupOf, StatedScalars,
    ← Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subtype.ext (Subgroup.mem_center_iff.mp hz g)

end CFSG.Quasithin.Vol2.Ch11.SecA.BK11

namespace CFSG.ClassicalInvolution.Upgrade
open CFSG.Assembly.LowTwoRank
open Matrix
variable {K : Type} {L : Type} [Field K] [Field L]

public theorem statedQuadMinus_comp (φ : K ≃+* L) {n : ℕ} {b c : K} {b' c' : L} (hb : φ b = b')
    (hc : φ c = c') (v : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) :
    StatedQuadMinus n L b' c' (φ ∘ v) = φ (StatedQuadMinus n K b c v) := by
  subst hb hc
  simp only [StatedQuadMinus, Function.comp_apply, map_add, map_mul, map_pow, map_sum]

end CFSG.ClassicalInvolution.Upgrade

namespace CFSG.Quasithin.Vol2.Ch11.SecA.BK11
open CFSG.Assembly.LowTwoRank
variable {K : Type} [Field K]

public theorem scalars_pow_three {H : Subgroup (GL (Fin 3) K)}
    (hdet : ∀ x ∈ H, (x : Matrix (Fin 3) (Fin 3) K).det = 1) :
    ∀ z ∈ (StatedScalars (Fin 3) K).subgroupOf H, z ^ 3 = 1 := by
  intro z hz
  rw [Subgroup.mem_subgroupOf] at hz
  obtain ⟨u, hu⟩ := hz
  have hd := hdet _ z.2
  rw [← hu, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
    Fin.prod_const] at hd
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ← hu, Matrix.GeneralLinearGroup.coe_scalar,
    ← map_pow, hd, map_one]
  rfl

end CFSG.Quasithin.Vol2.Ch11.SecA.BK11

namespace CFSG.Blueprint.EvenSource
open CFSG.Assembly.LowTwoRank
open Module
open Matrix
variable {K : Type} {L : Type} [Field K] [Field L] (φ : K ≃+* L)

public theorem statedQuadPlus_map (n : ℕ) (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n L (φ ∘ v) = φ (StatedQuadPlus n K v) := by
  simp only [StatedQuadPlus, Function.comp_apply, map_sum, map_mul]

end CFSG.Blueprint.EvenSource
