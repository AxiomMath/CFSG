module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Open.StatedAPI

public section

namespace CFSG.Assembly.LowTwoRank

open Matrix

export CFSG.Open.StatedAPI (statedSL_eq_range_toGL)

@[expose] noncomputable def specialLinearGroupEquivStatedSL (n : ℕ) (K : Type) [Field K] :
    SpecialLinearGroup (Fin n) K ≃* StatedSL n K :=
  (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).trans
    (MulEquiv.subgroupCongr (statedSL_eq_range_toGL n K).symm)

theorem specialLinearGroupEquivStatedSL_coe (n : ℕ) (K : Type) [Field K]
    (A : SpecialLinearGroup (Fin n) K) :
    ((specialLinearGroupEquivStatedSL n K A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = A :=
  rfl

theorem map_center_eq_statedScalars (n : ℕ) (K : Type) [Field K] :
    (Subgroup.center (SpecialLinearGroup (Fin n) K)).map
        (specialLinearGroupEquivStatedSL n K : SpecialLinearGroup (Fin n) K →* StatedSL n K) =
      (StatedScalars (Fin n) K).subgroupOf (StatedSL n K) := by
  ext x
  obtain ⟨A, rfl⟩ := (specialLinearGroupEquivStatedSL n K).surjective x
  have key : A ∈ Subgroup.center (SpecialLinearGroup (Fin n) K) ↔
      specialLinearGroupEquivStatedSL n K A ∈ (StatedScalars (Fin n) K).subgroupOf (StatedSL n K) := by
    rw [Subgroup.mem_subgroupOf, Matrix.SpecialLinearGroup.mem_center_iff, StatedScalars,
      MonoidHom.mem_range]
    constructor
    · rintro ⟨r, hr, hA⟩
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · have := hn
        exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [Fintype.card_fin, zero_pow (Fin.pos_iff_nonempty.mpr hn).ne'] at hr
        exact zero_ne_one hr
      refine ⟨Units.mk0 r hr0, Units.ext ?_⟩
      rw [GeneralLinearGroup.coe_scalar, specialLinearGroupEquivStatedSL_coe, ← hA]
      rfl
    · rintro ⟨c, hc⟩
      have hmat : (A : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) (c : K) := by
        rw [← specialLinearGroupEquivStatedSL_coe, ← hc, GeneralLinearGroup.coe_scalar]
      refine ⟨c, ?_, hmat.symm⟩
      have := A.prop
      rw [hmat, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at this
      exact this
  rw [← key, Subgroup.mem_map]
  constructor
  · rintro ⟨B, hB, hBA⟩
    rwa [(specialLinearGroupEquivStatedSL n K).injective hBA] at hB
  · intro h
    exact ⟨A, h, rfl⟩

@[expose] noncomputable def projectiveSpecialLinearGroupEquivStatedProj (n : ℕ) (K : Type) [Field K] :
    ProjectiveSpecialLinearGroup (Fin n) K ≃* StatedProj (StatedSL n K) :=
  QuotientGroup.congr _ _ (specialLinearGroupEquivStatedSL n K) (map_center_eq_statedScalars n K)

theorem statedClassicalModel_psl_two_of_mulEquiv (G : Type) [Group G] (p k : ℕ)
    [Fact p.Prime] (h5 : 5 ≤ p ^ k)
    (e : G ≃* ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) :
    StatedClassicalModel G .PSL 2 p k := by
  have hp : p.Prime := Fact.out
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h5
  refine ⟨⟨hp, Nat.one_le_iff_ne_zero.mpr hk, le_rfl, ?_, ?_⟩,
    GaloisField p k, inferInstance, inferInstance, GaloisField.card p k hk,
    ⟨e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 (GaloisField p k))⟩⟩
  · intro h
    simp only [Prod.mk.injEq, true_and] at h
    omega
  · intro h
    simp only [Prod.mk.injEq, true_and] at h
    omega

end CFSG.Assembly.LowTwoRank

end

namespace CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp
open CFSG.Assembly.LowTwoRank
open Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.Quasithin.FFC.SumNat.mem_statedSL_of_det_eq_one {n : ℕ} {A : GL (Fin n) K}
    (h : (A : Matrix (Fin n) (Fin n) K).det = 1) : A ∈ StatedSL n K :=
  CFSG.Open.StatedAPI.mem_statedSL_of_det h

end CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp

namespace CFSG.Quasithin.SmithD310U
open Matrix
open CFSG.Assembly.LowTwoRank
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem coe_symm_apply (γ : ↥(StatedSL 3 K)) :
    (((specialLinearGroupEquivStatedSL 3 K).symm γ : SpecialLinearGroup (Fin 3) K) :
        Matrix (Fin 3) (Fin 3) K) = ((γ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by
  have := specialLinearGroupEquivStatedSL_coe 3 K ((specialLinearGroupEquivStatedSL 3 K).symm γ)
  rw [MulEquiv.apply_symm_apply] at this
  exact this.symm

end CFSG.Quasithin.SmithD310U

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02
open CFSG
open Subgroup
open Blueprint
open Assembly.LowTwoRank
open Matrix
open CFSG.Assembly.LowTwoRank
variable {F : Type} [Field F]

end CFSG.ComponentClassification.Sol76.Sig.GSYard02

namespace CFSG.ASVolI
open CFSG.Open
variable {F : Type} [Field F]

public theorem burnsideC41b_exists_transvection (i j : Fin 3) (hij : i ≠ j) (t : F) :
    ∃ γ : ↥(StatedSL 3 F),
      ((γ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = Matrix.transvection i j t :=
  ⟨CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 3 F
    ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j hij t⟩, rfl⟩

end CFSG.ASVolI

namespace CFSG.Quasithin.MS93
open CFSG.Assembly.LowTwoRank
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem pow_three_eq_one_of_mem_center_statedSL {g : ↥(StatedSL 3 F)}
    (hg : g ∈ Subgroup.center ↥(StatedSL 3 F)) : g ^ 3 = 1 := by
  set e := specialLinearGroupEquivStatedSL 3 F
  obtain ⟨A, rfl⟩ := e.surjective g
  have hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F) := by
    rw [Subgroup.mem_center_iff]
    intro B
    apply e.injective
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.1 hg (e B)
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have hr3 : r ^ 3 = 1 := by simpa using hr
  have hA3 : A ^ 3 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, ← hrA, ← map_pow, hr3, map_one]
    rfl
  rw [← map_pow, hA3, map_one]

end CFSG.Quasithin.MS93

namespace CFSG.GH74.GLS.IVK.Prod3.LangC
open Subgroup
open CFSG
open CFSG.Assembly.LowTwoRank
variable {F : Type} [Field F]

public theorem mem_sl_iff {g : GL (Fin 2) F} :
    g ∈ StatedSL 2 F ↔ (g : Matrix (Fin 2) (Fin 2) F).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.GH74.GLS.IVK.Prod3.LangC

namespace CFSG.Quasithin.H13.S126P31
open CFSG.Open
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.Quasithin.H13.A5.center_statedSL_eq_statedScalars (n : ℕ) (F : Type) [Field F] :
    Subgroup.center ↥(StatedSL n F) = (StatedScalars (Fin n) F).subgroupOf (StatedSL n F) := by
  rw [← map_center_eq_statedScalars n F, Subgroup.map_center_eq]

end CFSG.Quasithin.H13.S126P31

namespace CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp
open CFSG.Assembly.LowTwoRank
open Matrix
variable {K : Type} [Field K]

public theorem center_statedSL (n : ℕ) :
    Subgroup.center ↥(StatedSL n K) = (StatedScalars (Fin n) K).subgroupOf (StatedSL n K) := by
  rw [← map_center_eq_statedScalars, Subgroup.map_center_eq]

end CFSG.Quasithin.EmptyFaithfulMultiple.F618Comp

namespace CFSG.Quasithin.EmptyFaithfulMultiple.C421
open CFSG.Open
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.RankThree.GF2n.Smith81.Smith23E1.center_statedSL_two_bot (K : Type) [Field K] [CharP K 2] :
    Subgroup.center ↥(CFSG.Assembly.LowTwoRank.StatedSL 2 K) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  set e := specialLinearGroupEquivStatedSL 2 K
  have hB : e.symm A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [Subgroup.mem_center_iff] at hA ⊢
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hA (e g)
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hB
  rw [Fintype.card_fin] at hr
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hr0 : (r + 1) ^ 2 = 0 := by linear_combination hr + (r + 1) * h2
  have hr1 : r = 1 := by
    have h := pow_eq_zero_iff (two_ne_zero) |>.mp hr0
    have : r = -1 := eq_neg_of_add_eq_zero_left h
    rw [this, CharTwo.neg_eq]
  rw [hr1, map_one] at hrA
  have h1 : e.symm A = 1 := Subtype.ext hrA.symm
  rw [Subgroup.mem_bot, ← e.apply_symm_apply A, h1, map_one]

end CFSG.Quasithin.EmptyFaithfulMultiple.C421

namespace CFSG.Quasithin.B5.P5
open CFSG.Assembly.LowTwoRank
open Matrix

public theorem det_statedSL {n : ℕ} {K : Type} [Field K] (γ : ↥(StatedSL n K)) :
    ((γ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
  have h := (specialLinearGroupEquivStatedSL n K).apply_symm_apply γ
  rw [← h, specialLinearGroupEquivStatedSL_coe]
  exact ((specialLinearGroupEquivStatedSL n K).symm γ).2

end CFSG.Quasithin.B5.P5

namespace CFSG.RankThree.DegreeFiveSection
open CFSG
open CFSG.Assembly.LowTwoRank
open scoped Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.GH74.GLS.IVK.Proofs2.linConj_mem_statedSL {n : ℕ} (g : GL (Fin n) K) :
    g ∈ StatedSL n K ↔ (g : Matrix (Fin n) (Fin n) K).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.RankThree.DegreeFiveSection

namespace CFSG.Quasithin.Vol2.Ch10.SecB.KL7
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank
open scoped Matrix

public theorem _root_.CFSG.Quasithin.S153E58.mem_statedSL_three_two (g : GL (Fin 3) (ZMod 2)) : g ∈ StatedSL 3 (ZMod 2) :=
  CFSG.Open.StatedAPI.mem_statedSL_zmod_two g

end CFSG.Quasithin.Vol2.Ch10.SecB.KL7

namespace CFSG.Quasithin.H13.KGLie
open CFSG.Open
open Subgroup
open CFSG.Assembly.LowTwoRank (StatedSL specialLinearGroupEquivStatedSL specialLinearGroupEquivStatedSL_coe)
open scoped Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
public theorem det_stated3 (γ : ↥(StatedSL 3 F)) :
    ((γ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F).det = 1 := by
  obtain ⟨A, rfl⟩ := (specialLinearGroupEquivStatedSL 3 F).surjective γ
  rw [specialLinearGroupEquivStatedSL_coe]
  exact A.2

end CFSG.Quasithin.H13.KGLie

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem card_specialLinearGroup_five (hK : Nat.card K = 2) :
    Nat.card (SpecialLinearGroup (Fin 5) K) = 9999360 := by
  rw [Nat.card_congr (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 5 K).toEquiv]
  exact CFSG.Open.StatedAPI.card_statedSL_five_of_card_eq_two hK

end CFSG.RankThree.PartTwo.Sec21.Hering214

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem card_specialLinearGroup_four (hK : Nat.card K = 2) :
    Nat.card (SpecialLinearGroup (Fin 4) K) = 20160 := by
  rw [Nat.card_congr (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 4 K).toEquiv]
  exact CFSG.Open.StatedAPI.card_statedSL_four_of_card_eq_two hK

end CFSG.RankThree.PartTwo.Sec21.Hering214

namespace CFSG.Quasithin.MS93
open CFSG.Assembly.LowTwoRank
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem card_center_statedSL_three_le : Nat.card ↥(Subgroup.center ↥(StatedSL 3 F)) ≤ 3 := by
  set e := specialLinearGroupEquivStatedSL 3 F
  have h1 : Nat.card ↥(Subgroup.center ↥(StatedSL 3 F)) =
      Nat.card ↥(Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F)) := by
    rw [← Subgroup.map_center_eq e]
    exact Subgroup.card_map_of_injective e.injective
  have e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (n := Fin 3) (R := F) 0
  rw [h1, Nat.card_congr e.toEquiv, Fintype.card_fin]
  exact card_rootsOfUnity (R := F) (k := 3)

end CFSG.Quasithin.MS93

namespace CFSG.ComponentClassification.UnbalancedGS.RankSmallSources
open Subgroup
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.RankThree.PartOne.statedClassicalModel_congr {G G' : Type} [Group G] [Group G'] (e : G' ≃* G)
    {t : StatedLieTag} {n p f : ℕ} (h : StatedClassicalModel G t n p f) :
    StatedClassicalModel G' t n p f :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv e.symm h

end CFSG.ComponentClassification.UnbalancedGS.RankSmallSources

namespace CFSG.Quasithin.B69

open CFSG.Assembly.LowTwoRank in
public theorem nontrivial_statedSL_two {K : Type} [Field K] : Nontrivial ↥(StatedSL 2 K) := by
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) K) := by
    refine ⟨⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, 1, fun h => ?_⟩⟩
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) K =>
      (g : Matrix (Fin 2) (Fin 2) K) 0 1) h
    simp at this
  exact (specialLinearGroupEquivStatedSL 2 K).injective.nontrivial

end CFSG.Quasithin.B69

namespace CFSG.Quasithin.Vol2.Ch11.SecC.B51
open CFSG.Open
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.Quasithin.HSRuLoc.c134Ex_fixed_zero {K : Type} [Field K] (x : Fin 3 → K)
    (h : ∀ g : ↥(StatedSL 3 K),
      ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).mulVec x = x) : x = 0 := by
  by_contra hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hx (funext h')
  obtain ⟨i, hij⟩ : ∃ i : Fin 3, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  have hA := h (specialLinearGroupEquivStatedSL 3 K (Matrix.SpecialLinearGroup.transvection hij 1))
  have hcoe : (((specialLinearGroupEquivStatedSL 3 K
      (Matrix.SpecialLinearGroup.transvection hij 1) : ↥(StatedSL 3 K)) : GL (Fin 3) K) :
        Matrix (Fin 3) (Fin 3) K) = 1 + Matrix.single i j 1 := rfl
  rw [hcoe] at hA
  have hi := congrFun hA i
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec, Pi.add_apply,
    Function.update_self, one_mul, add_eq_left] at hi
  exact hj hi

end CFSG.Quasithin.Vol2.Ch11.SecC.B51

namespace CFSG.GroupTheory.GomiThm45Counterexample
open CFSG.Open
open scoped IsMulCommutative

public theorem exists_not_commute_statedSL_two_g45f1 (K : Type) [Field K] :
    ∃ a b : ↥(StatedSL 2 K), a * b ≠ b * a := by
  let A : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hAB : A * B ≠ B * A := by
    intro h
    have hentry := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) K =>
      (M : Matrix (Fin 2) (Fin 2) K) 0 0) h
    have h1 : ((A * B : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 0 = 1 + 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, B]
    have h2 : ((B * A : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 0 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, B]
    rw [h1, h2] at hentry
    have h10 : (1 : K) = 0 := by
      refine add_left_cancel (a := (1 : K)) (b := 1) (c := 0) ?_
      rw [add_zero]
      exact hentry
    exact one_ne_zero h10
  let e := CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 K
  refine ⟨e A, e B, ?_⟩
  intro h
  apply hAB
  have h' : e (A * B) = e (B * A) := by simpa only [map_mul] using h
  exact e.injective h'

end CFSG.GroupTheory.GomiThm45Counterexample

namespace CFSG.GH74.GLS.Stage4.Rest
open CFSG
open CFSG.GH74.GLS.Stage4
open CFSG.Assembly.LowTwoRank

public theorem ng_card_statedSL {F : Type} [Field F] [Finite F] :
    Nat.card ↥(StatedSL 2 F) = Nat.card F * (Nat.card F ^ 2 - 1) :=
  CFSG.Open.StatedAPI.card_statedSL_two F

end CFSG.GH74.GLS.Stage4.Rest

namespace CFSG.Quasithin.R3c23
open CFSG.Assembly.LowTwoRank

public theorem pairB_card_statedSL_two_pow {F : Type} [Field F] [Finite F] {n : ℕ}
    (hF : Nat.card F = 2 ^ n) : Nat.card ↥(StatedSL 2 F) = 2 ^ n * (2 ^ (2 * n) - 1) := by
  rw [GH74.GLS.Stage4.Rest.ng_card_statedSL, hF, pow_mul' 2 2 n]

end CFSG.Quasithin.R3c23

namespace CFSG.Quasithin.H13.A5
open CFSG.QuasithinUnique
open CFSG.Quasithin
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.Quasithin.card_statedSL_three1527d {K : Type} [Field K] [Finite K] :
    Nat.card ↥(StatedSL 3 K) =
      Nat.card K ^ 3 * ((Nat.card K ^ 2 - 1) * (Nat.card K ^ 3 - 1)) :=
  CFSG.Open.StatedAPI.card_statedSL_three K

end CFSG.Quasithin.H13.A5

namespace CFSG.RankThree.Classical2
open Matrix
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

public theorem statedSU_le_ker_det (n q : ℕ) (K : Type) [Field K] :
    StatedSU n q K ≤ (GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker :=
  (CFSG.Open.StatedAPI.statedSU_le_statedSL n q K).trans
    (CFSG.Open.StatedAPI.statedSL_eq_ker_det n K).le

end CFSG.RankThree.Classical2

namespace CFSG.RankThree.SubgroupLists
open Matrix
open Subgroup
open CFSG.Assembly.LowTwoRank

public theorem mem_statedSL_iff {n : ℕ} {L : Type} [Field L] (A : GL (Fin n) L) :
    A ∈ StatedSL n L ↔ (A : Matrix (Fin n) (Fin n) L).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.RankThree.SubgroupLists

namespace CFSG.SectionRank.EvenCover
open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Steinberg

public theorem statedScalars_subgroupOf_statedSp_eq_bot {K : Type} [Field K] [CharP K 2] (n : ℕ) :
    (StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K) = ⊥ :=
  CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot

end CFSG.SectionRank.EvenCover

namespace CFSG.Quasithin.SmithD321
open CFSG.Open
open CFSG.Assembly.LowTwoRank
open scoped Matrix
variable {K : Type} [Field K]

public theorem card_statedSL_two [Finite K] {n : ℕ} (hK : Nat.card K = 2 ^ n) :
    Nat.card ↥(StatedSL 2 K) = 2 ^ n * (4 ^ n - 1) := by
  have := Fintype.ofFinite K
  rw [← Nat.card_congr (specialLinearGroupEquivStatedSL 2 K).toEquiv, Matrix.card_SL_field,
    Fin.prod_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  rw [← Nat.card_eq_fintype_card, hK]
  have h4 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos : 0 < 2 ^ n - 1 := by
    have h := Finite.one_lt_card (α := K)
    rw [hK] at h
    omega
  have h1 : (2 ^ n) ^ 2 - 2 ^ n = 2 ^ n * (2 ^ n - 1) := by rw [Nat.mul_sub_one, sq]
  rw [h1, h4, show (4 ^ n - 1) * (2 ^ n * (2 ^ n - 1)) = 2 ^ n * (4 ^ n - 1) * (2 ^ n - 1) by
    ring, Nat.mul_div_cancel _ hpos]

end CFSG.Quasithin.SmithD321

namespace CFSG.AGLEmbedding.KFactProofs.AlphaFive
open CFSG.RankThree.Classical2
open CFSG.Assembly.LowTwoRank
open CFSG.LinearGroups
variable {F : Type} [Field F] {n : ℕ}

public theorem mem_statedSL_iff {A : GL (Fin n) F} :
    A ∈ StatedSL n F ↔ (A : Matrix (Fin n) (Fin n) F).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.AGLEmbedding.KFactProofs.AlphaFive

namespace CFSG.ComponentClassification.AutL2Facts
open Subgroup
open CFSG.Assembly.LowTwoRank (StatedSL StatedProj specialLinearGroupEquivStatedSL projectiveSpecialLinearGroupEquivStatedProj statedSL_eq_range_toGL)
variable {F₁ : Type} [Field F₁]

public theorem mem_statedSL_iff (A : GL (Fin 2) F₁) :
    A ∈ StatedSL 2 F₁ ↔ (A : Matrix (Fin 2) (Fin 2) F₁).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.ComponentClassification.AutL2Facts

namespace CFSG.Quasithin.H13.A7
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank
open Subgroup
open Matrix
open scoped commutatorElement
variable {K : Type} [Field K]

public theorem det_of_mem_statedSL {n : ℕ} (γ : ↥(StatedSL n K)) :
    ((γ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL γ.2

end CFSG.Quasithin.H13.A7

namespace CFSG.Quasithin.H13.Sp4E
open CFSG.Assembly.LowTwoRank
open CFSG.Quasithin
variable {F : Type} [Field F]

public theorem statedScalars_subgroupOf_statedSp_eq_bot [CharP F 2] :
    (StatedScalars (Fin 2 ⊕ Fin 2) F).subgroupOf (StatedSp 2 F) = ⊥ :=
  CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot

end CFSG.Quasithin.H13.Sp4E

namespace CFSG.Quasithin.H13.Ch4.CentK
open CFSG.Assembly.LowTwoRank
open Matrix
open CFSG.Open
open scoped commutatorElement

public theorem isSimpleGroup_statedSL2_S3 {F : Type} [Field F] [Finite F] [CharP F 2]
    (h4 : 4 ≤ Nat.card F) : IsSimpleGroup ↥(StatedSL 2 F) := by
  have := isSimpleGroup_SL_two_of_charTwo h4
  exact (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 F).symm.isSimpleGroup

end CFSG.Quasithin.H13.Ch4.CentK
