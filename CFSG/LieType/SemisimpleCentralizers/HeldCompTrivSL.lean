module

public import CFSG.LieType.SemisimpleCentralizers.HeldSLFacts
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBGeneralLinearNative
public import CFSG.Models.PGLSimple
public import CFSG.CharacterTheory.Burnside
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.CharacterTheory.Burnside
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LieType.SemisimpleCentralizers.Held

open CFSG.Open CFSG.Open.StatedAPI Matrix
open scoped commutatorElement

theorem hct_nontrivial_of_isComponentOf_top {Γ : Type*} [Group Γ] {X : Subgroup Γ}
    (hX : IsComponentOf X ⊤) : Nontrivial X := by
  have hq : IsSimpleGroup (X ⧸ Subgroup.center X) := hX.2.2.2
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hq
  exact (QuotientGroup.mk_surjective :
    Function.Surjective (QuotientGroup.mk : X → X ⧸ Subgroup.center X)).nontrivial

theorem hct_comp_eq_top_of_central_quotient {Γ : Type*} [Group Γ] (Z : Subgroup Γ) [Z.Normal]
    (hZ : Z ≤ Subgroup.center Γ) (hperf : Group.IsPerfect Γ) (hsimp : IsSimpleGroup (Γ ⧸ Z))
    {X : Subgroup Γ} (hX : IsComponentOf X ⊤) : X = ⊤ := by
  have hsub : IsSubnormal (X.map (QuotientGroup.mk' Z))
      ((⊤ : Subgroup Γ).map (QuotientGroup.mk' Z)) :=
    CFSG.Open.IsSubnormal.map (QuotientGroup.mk' Z) hX.2.1
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Z)] at hsub
  have := hsimp
  have hB : IsSimpleGroup (↥(⊤ : Subgroup (Γ ⧸ Z))) := Subgroup.topEquiv.isSimpleGroup
  rcases CFSG.Open.IsSubnormal.eq_bot_or_eq_of_isSimpleGroup hsub hB with hbot | htop
  ·
    exfalso
    have hcomm : ∀ a b : X, a * b = b * a := by
      intro a b
      have ha : (a : Γ) ∈ Subgroup.center Γ := by
        have hmem : QuotientGroup.mk' Z (a : Γ) ∈ X.map (QuotientGroup.mk' Z) :=
          Subgroup.mem_map_of_mem _ a.2
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hZ ((QuotientGroup.eq_one_iff (a : Γ)).mp hmem)
      apply Subtype.ext
      exact (Subgroup.mem_center_iff.mp ha (b : Γ)).symm
    exact Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux.not_isQuasisimple_of_comm hcomm hX.2.2
  ·
    have hcov : ∀ g : Γ, ∃ x ∈ X, ∃ z ∈ Z, g = x * z := by
      intro g
      have hg : QuotientGroup.mk' Z g ∈ X.map (QuotientGroup.mk' Z) := by
        rw [htop]
        exact Subgroup.mem_top _
      obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.mp hg
      have hxg' : (x : Γ ⧸ Z) = (g : Γ ⧸ Z) := hxg
      exact ⟨x, hx, x⁻¹ * g, QuotientGroup.eq.mp hxg', by group⟩
    have hle : commutator Γ ≤ X := by
      show ⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ ≤ X
      refine Subgroup.commutator_le.mpr fun g _ h _ => ?_
      obtain ⟨x, hx, z, hz, rfl⟩ := hcov g
      obtain ⟨y, hy, w, hw, rfl⟩ := hcov h
      rw [commutatorElement_mul_center_left (hZ hz),
        commutator_mul_central_right (hZ hw), commutatorElement_def]
      exact X.mul_mem (X.mul_mem (X.mul_mem hx hy) (X.inv_mem hx)) (X.inv_mem hy)
    rw [Group.isPerfect_def.mp hperf] at hle
    exact eq_top_iff.mpr hle

theorem hct_comp_eq_top_of_perfect_statedProj {n : ℕ} {K : Type} [Field K]
    (H : Subgroup (GL (Fin n) K)) (hperf : Group.IsPerfect H)
    (hsimp : IsSimpleGroup (StatedProj H)) {X : Subgroup H} (hX : IsComponentOf X ⊤) :
    X = ⊤ := by
  refine hct_comp_eq_top_of_central_quotient ((StatedScalars (Fin n) K).subgroupOf H) ?_ hperf
    hsimp hX
  intro x hx
  rw [Subgroup.mem_subgroupOf, statedScalars_eq_center, Subgroup.mem_center_iff] at hx
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subtype.ext (hx (g : GL (Fin n) K))

theorem hct_not_component_top_of_isSolvable {Γ : Type*} [Group Γ] (hs : Group.IsSolvable Γ)
    {X : Subgroup Γ} (hX : IsComponentOf X ⊤) : False := by
  have := hs
  have := hct_nontrivial_of_isComponentOf_top hX
  have : Group.IsPerfect X := Group.isPerfect_def.mpr hX.2.2.1
  exact Group.IsPerfect.not_isSolvable (G := X) inferInstance

theorem hct_not_component_top_of_subsingleton {Γ : Type*} [Group Γ] [Subsingleton Γ]
    {X : Subgroup Γ} (hX : IsComponentOf X ⊤) : False := by
  have := hct_nontrivial_of_isComponentOf_top hX
  have : Subsingleton X := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact (not_subsingleton X) inferInstance

theorem hct_isPerfect_statedSL {d : ℕ} (K : Type) [Field K] [Finite K] (hd : 2 ≤ d)
    (h22 : d ≠ 2 ∨ Nat.card K ≠ 2) (h23 : d ≠ 2 ∨ Nat.card K ≠ 3) :
    Group.IsPerfect (StatedSL d K) := by
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin d) K) :=
    CFSG.ComponentClassification.CatalogueBGeneralLinear.specialLinear_perfect d K hd h22 h23
  exact Group.IsPerfect.ofSurjective
    (f := (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL d K).toMonoidHom)
    (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL d K).surjective

theorem hct_isQuasisimple_statedSL {d : ℕ} (K : Type) [Field K] [Finite K] (hd : 2 ≤ d)
    (h22 : d ≠ 2 ∨ Nat.card K ≠ 2) (h23 : d ≠ 2 ∨ Nat.card K ≠ 3) :
    CFSG.Open.IsQuasisimple (StatedSL d K) := by
  refine ⟨Group.isPerfect_def.mp (hct_isPerfect_statedSL K hd h22 h23), ?_⟩
  have := isSimpleGroup_statedProj_statedSL K hd h22 h23
  exact (QuotientGroup.quotientMulEquivOfEq (center_statedSL_eq d)).isSimpleGroup

theorem SLComponentsTrivial_holds : SLComponentsTrivial := by
  unfold SLComponentsTrivial
  intro d K _ _ X hX
  by_cases hd : d ≤ 1
  · have := LocalAnalysis.UniquenessCase.PartTwo.s16h_subsingleton_statedSL_of_le_one (K := K) hd
    exact (hct_not_component_top_of_subsingleton hX).elim
  · have hd2 : 2 ≤ d := by omega
    by_cases hexc : d = 2 ∧ (Nat.card K = 2 ∨ Nat.card K = 3)
    ·
      obtain ⟨rfl, hK⟩ := hexc
      have hcard : Nat.card (StatedSL 2 K) = Nat.card K * (Nat.card K ^ 2 - 1) :=
        card_statedSL_two K
      rcases hK with hK | hK
      · have hs : Group.IsSolvable (StatedSL 2 K) :=
          SignalizerFunctorTheorem.NearModels.isSolvable_of_natCard (p := 2) (q := 3) (a := 1) (b := 1) Nat.prime_two
            Nat.prime_three (by norm_num) (by rw [hcard, hK]; norm_num)
        exact (hct_not_component_top_of_isSolvable hs hX).elim
      · have hs : Group.IsSolvable (StatedSL 2 K) :=
          SignalizerFunctorTheorem.NearModels.isSolvable_of_natCard (p := 2) (q := 3) (a := 3) (b := 1) Nat.prime_two
            Nat.prime_three (by norm_num) (by rw [hcard, hK]; norm_num)
        exact (hct_not_component_top_of_isSolvable hs hX).elim
    · have h22 : d ≠ 2 ∨ Nat.card K ≠ 2 := by
        by_cases h : d = 2
        · exact Or.inr fun hK => hexc ⟨h, Or.inl hK⟩
        · exact Or.inl h
      have h23 : d ≠ 2 ∨ Nat.card K ≠ 3 := by
        by_cases h : d = 2
        · exact Or.inr fun hK => hexc ⟨h, Or.inr hK⟩
        · exact Or.inl h
      exact hct_comp_eq_top_of_perfect_statedProj (StatedSL d K)
        (hct_isPerfect_statedSL K hd2 h22 h23)
        (isSimpleGroup_statedProj_statedSL K hd2 h22 h23) hX

end CFSG.LieType.SemisimpleCentralizers.Held

end

namespace CFSG.StandardType
open CFSG.Open (StatedSU StatedSL)

public theorem isSolvable_statedSU_of_le_one {m Q : ℕ} {E : Type} [Field E] (hm : m ≤ 1) :
    Group.IsSolvable ↥(StatedSU m Q E) := by
  have : Subsingleton ↥(StatedSU m Q E) := by
    have := LocalAnalysis.UniquenessCase.PartTwo.s16h_subsingleton_statedSL_of_le_one
      (K := E) (n := m) hm
    refine ⟨fun x y => ?_⟩
    have h := Subsingleton.elim (α := ↥(CFSG.Open.StatedSL m E))
      ⟨x.1, CFSG.Open.StatedAPI.statedSU_le_statedSL m Q E x.2⟩
      ⟨y.1, CFSG.Open.StatedAPI.statedSU_le_statedSL m Q E y.2⟩
    exact Subtype.ext (congrArg (fun z : ↥(CFSG.Open.StatedSL m E) => (z : GL (Fin m) E)) h)
  infer_instance

end CFSG.StandardType

namespace CFSG.LocalAnalysis.GLTheoremA.K1419
open CFSG.Open
open Matrix
open CFSG.LieType.SemisimpleCentralizers.Held

public theorem component_GL_eq_statedSL (hSL : SLComponentsTrivial)
    {b : ℕ} {E : Type} [Field E] [Finite E]
    {J : Subgroup (GL (Fin b) E)} (hJ : IsComponentOf J ⊤) :
    J = StatedSL b E := by
  have hle : J ≤ StatedSL b E := by
    have hperf : Group.IsPerfect ↥J := Group.isPerfect_def.mpr hJ.2.2.1
    have hcomm : ⁅J, J⁆ ≤ ⁅(⊤ : Subgroup (GL (Fin b) E)), ⊤⁆ :=
      Subgroup.commutator_mono hJ.1 hJ.1
    have hGL : ⁅(⊤ : Subgroup (GL (Fin b) E)), ⊤⁆ ≤ StatedSL b E :=
      Subgroup.commutator_le.mpr fun x _ y _ => commutatorElement_mem_statedSL x y
    rw [Subgroup.isPerfect_iff.mp hperf] at hcomm
    exact hcomm.trans hGL
  have hsub : CFSG.Open.IsSubnormal J (StatedSL b E) := by
    have h := CFSG.Open.IsSubnormal.inf_of_le hJ.2.1
      (le_top : StatedSL b E ≤ ⊤)
    rwa [inf_eq_left.mpr hle] at h
  have hcomp : IsComponentOf J (StatedSL b E) := ⟨hle, hsub, hJ.2.2⟩
  have htop : (J.subgroupOf (StatedSL b E)) = ⊤ :=
    hSL b E _ (LieType.SemisimpleCentralizers.Held.isComponentOf_subgroupOf_top_of hcomp)
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)

end CFSG.LocalAnalysis.GLTheoremA.K1419
