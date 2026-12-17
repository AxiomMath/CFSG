module

public import CFSG.LocalAnalysis.StandardType.GGRootCentKGTagsDefs
import CFSG.LocalAnalysis.StandardType.GGReverseMarking
import CFSG.RankThree.PartOne.KC.SymplecticInnerPlaneAlt6
import CFSG.LocalAnalysis.SeitzReduction.F4PilotQ2Sp4TwoRootSix
import CFSG.LocalAnalysis.SeitzReduction.LinearPilotTorus
import CFSG.ClassicalInvolution.Models.SymplecticPairs.RootSp2
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.RankThree.PartOne.KC.SymplecticInnerPlaneCore
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Assembly.GL83LieDefs
import CFSG.Shared.LocalAnalysis.StandardType.GGReverseMarking
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Assembly.LowTwoRank CFSG.RankThree.PartTwo.Sec21

theorem largeEvenMarking_inn_of_statedClassicalModel {X : Type} [Group X]
    (hX : CFSG.Assembly.IsQuasisimple X) {t : StatedLieTag} {n f : ℕ}
    (hM : StatedClassicalModel (X ⧸ Subgroup.center X) t n 2 f) :
    LargeEvenMarking X (fun lab R _ I _ _ => GGChevStTag lab ∧ LargeEvenInnSet R ⊆ I) := by
  obtain ⟨-, hf, hadm⟩ := hM.1
  cases t with
  | PSL =>
    obtain ⟨hn, h22, -⟩ := hadm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m = 1 → 2 ≤ f := by
      rintro rfl
      by_contra hlt
      exact h22 (by rw [show f = 1 by omega]; rfl)
    have hlab : LargeEvenInLambda2 (⟨.A, m, f⟩ : LargeEvenLabel) :=
      ⟨hf, (by omega : 1 ≤ m), hm⟩
    refine largeEvenMarking_of_rawDatum_inn hX hlab (by simp [GGChevStTag]) ?_
      (fun _ _ _ _ h => h)
    exact LocalAnalysis.GLTheoremA.lemma119_recipeLinear_inn (recipeLinear_of_statedClassicalModel hM)
  | PSU =>
    obtain ⟨hn, h32⟩ := hadm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m = 2 → 2 ≤ f := by
      rintro rfl
      by_contra hlt
      exact h32 (by rw [show f = 1 by omega]; rfl)
    have hlab : LargeEvenInLambda2 (⟨.twA, m, f⟩ : LargeEvenLabel) :=
      ⟨hf, (by omega : 2 ≤ m), hm⟩
    refine largeEvenMarking_of_rawDatum_inn hX hlab (by simp [GGChevStTag]) ?_
      (fun _ _ _ _ h => h)
    exact LocalAnalysis.GLTheoremA.lemma119_recipeUnitary_inn (recipeUnitary_of_statedClassicalModel hM)
  | PSp =>
    obtain ⟨hn, h22⟩ := hadm
    have hm : n = 2 → 2 ≤ f := by
      rintro rfl
      by_contra hlt
      exact h22 (by rw [show f = 1 by omega]; rfl)
    have hlab : LargeEvenInLambda2 (⟨.C, n, f⟩ : LargeEvenLabel) := ⟨hf, hn, hm⟩
    refine largeEvenMarking_of_rawDatum_inn hX hlab (by simp [GGChevStTag]) ?_
      (fun _ _ _ _ h => h)
    exact LocalAnalysis.GLTheoremA.lemma119_recipeSymplectic_inn (recipeSymplectic_of_statedClassicalModel hM)
  | POmegaOdd => exact absurd rfl hadm.2
  | POmegaPlus =>
    have h3 : n ≠ 3 := by omega
    have hlab : LargeEvenInLambda2 (⟨.D, n, f⟩ : LargeEvenLabel) :=
      ⟨hf, (by omega : 3 ≤ n)⟩
    refine largeEvenMarking_of_rawDatum_inn hX hlab (by simp [GGChevStTag]) ?_
      (fun _ _ _ _ h => h)
    simpa only [LargeEvenRawDatum, h3, ↓reduceIte] using
      recipeOmegaPlus_inn (recipeOmegaPlus_of_statedClassicalModel hM)
  | POmegaMinus =>
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have hlab : LargeEvenInLambda2 (⟨.twD, n, f⟩ : LargeEvenLabel) :=
      ⟨hf, (by omega : 2 ≤ n)⟩
    refine largeEvenMarking_of_rawDatum_inn hX hlab (by simp [GGChevStTag]) ?_
      (fun _ _ _ _ h => h)
    simpa only [LargeEvenRawDatum, h2, h3, ↓reduceIte] using
      recipeOmegaMinus_inn (recipeOmegaMinus_of_statedClassicalModel hM)
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4 | twistedB2 | twistedG2 | twistedF4 | Tits =>
    exact hM.2.elim

theorem isQuasisimple_largeEvenMarking_of_equiv_statedSp {X : Type} [Group X] {K : Type}
    [Field K] [Finite K] {m f : ℕ} (hK : Nat.card K = 2 ^ f) (hm : 2 ≤ m)
    (hmf : (m, 2 ^ f) ≠ (2, 2)) (e : X ≃* ↥(StatedSp m K)) :
    CFSG.Assembly.IsQuasisimple X ∧
      LargeEvenMarking X (fun lab R _ I _ _ => GGChevStTag lab ∧ LargeEvenInnSet R ⊆ I) := by
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | h
    · rw [pow_zero] at hK
      have := Finite.one_lt_card (α := K)
      omega
    · exact h
  have hSp : CFSG.IsQuasisimple (StatedSp m K) := by
    refine CFSG.LieType.Universal.Symplectic.isQuasisimple m K (by omega) ?_
    by_cases h2 : Nat.card K = 2
    · right; right
      refine ⟨h2, ?_⟩
      have hp : 2 ^ f = 2 := by rw [← hK]; exact h2
      by_contra hlt
      exact hmf (by rw [show m = 2 by omega, hp])
    · left; right
      have hf2 : 2 ≤ f := by
        rcases Nat.lt_or_ge f 2 with hlt | hge
        · have hf1 : f = 1 := by omega
          subst hf1
          rw [pow_one] at hK
          exact (h2 hK).elim
        · exact hge
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf2
        _ = Nat.card K := hK.symm
  have hX : CFSG.Assembly.IsQuasisimple X :=
    CFSG.Assembly.IsQuasisimple.of_mulEquiv e ⟨hSp.1.commutator_eq_top, hSp.2.1⟩
  have hModel : StatedClassicalModel (X ⧸ Subgroup.center X) .PSp m 2 f := by
    refine ⟨⟨Nat.prime_two, hf, hm, hmf⟩, K, inferInstance, inferInstance, hK, ⟨?eZ⟩⟩
    exact (QuotientGroup.congr (Subgroup.center X) (Subgroup.center (StatedSp m K)) e
      (Subgroup.map_center_eq e)).trans
      (CFSG.LieType.Universal.Symplectic.centerQuotientEquiv m K)
  exact ⟨hX, largeEvenMarking_inn_of_statedClassicalModel hX hModel⟩

theorem isQuasisimple_largeEvenMarking_of_equiv_SL2 {X : Type} [Group X] {K : Type}
    [Field K] [Finite K] {f : ℕ} (hK : Nat.card K = 2 ^ f) (hf : 2 ≤ f)
    (e : X ≃* Matrix.SpecialLinearGroup (Fin 2) K) :
    CFSG.Assembly.IsQuasisimple X ∧
      LargeEvenMarking X (fun lab R _ I _ _ => GGChevStTag lab ∧ LargeEvenInnSet R ⊆ I) := by
  have h4 : 4 ≤ Nat.card K := by
    rw [hK]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hSL : CFSG.IsQuasisimple (Matrix.SpecialLinearGroup (Fin 2) K) :=
    CFSG.SeitzReduction.LinearPilot.isQuasisimple_specialLinearGroup_of_le le_rfl (Or.inr h4)
  have hX : CFSG.Assembly.IsQuasisimple X :=
    CFSG.Assembly.IsQuasisimple.of_mulEquiv e ⟨hSL.1.commutator_eq_top, hSL.2.1⟩
  have hModel : StatedClassicalModel (X ⧸ Subgroup.center X) .PSL 2 2 f := by
    refine ⟨⟨Nat.prime_two, (by omega : 1 ≤ f), le_rfl, ?_, ?_⟩, K, inferInstance,
      inferInstance, hK, ⟨?eZ⟩⟩
    · intro h
      rw [Prod.mk.injEq] at h
      omega
    · intro h
      rw [Prod.mk.injEq] at h
      have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
      rw [h.2] at h2
      norm_num at h2
    · exact (QuotientGroup.congr (Subgroup.center X)
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) e
        (Subgroup.map_center_eq e)).trans
        (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 K)
  exact ⟨hX, largeEvenMarking_inn_of_statedClassicalModel hX hModel⟩

theorem isQuasisimple_largeEvenMarking_commutator_of_equiv_statedSp_two {G : Type} [Group G]
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) {T : Subgroup G}
    (e : ↥T ≃* ↥(StatedSp 2 K)) :
    CFSG.Assembly.IsQuasisimple ↥⁅T, T⁆ ∧
      LargeEvenMarking ↥⁅T, T⁆ (fun lab _R _ I _ θ => GGChevStTag lab ∧
        ∀ α ∈ {α : MulAut ↥⁅T, T⁆ | ∃ t ∈ T, ∀ y : ↥⁅T, T⁆,
            ((α y : ↥⁅T, T⁆) : G) = t⁻¹ * (y : G) * t},
          ∃ φ ∈ I, ∀ y : ↥⁅T, T⁆, φ (θ (QuotientGroup.mk y)) =
            θ (QuotientGroup.mk (α y))) := by
  let H : Subgroup (GL (Fin 2 ⊕ Fin 2) K) := ⁅LargeEvenSpGroup K 2, LargeEvenSpGroup K 2⁆
  let c₁ : ↥⁅T, T⁆ ≃* ↥(commutator ↥T) :=
    (((commutator ↥T).equivMapOfInjective T.subtype T.subtype_injective).trans
      (MulEquiv.subgroupCongr T.map_subtype_commutator)).symm
  let c₂ : ↥(commutator ↥T) ≃* ↥(commutator ↥(StatedSp 2 K)) :=
    ((commutator ↥T).equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr (by
        rw [commutator_def, commutator_def, Subgroup.map_commutator,
          ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 e.surjective]))
  let c₃ : ↥(commutator ↥(StatedSp 2 K)) ≃* ↥H :=
    ((commutator ↥(StatedSp 2 K)).equivMapOfInjective (StatedSp 2 K).subtype
      (Subgroup.subtype_injective _)).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator (StatedSp 2 K)))
  let e₁ : ↥⁅T, T⁆ ≃* ↥H := c₁.trans (c₂.trans c₃)
  have h₁ : ∀ x : ↥(commutator ↥T), ((c₁.symm x : ↥⁅T, T⁆) : G) = (x : G) := fun _ => rfl
  have h₂ : ∀ x : ↥(commutator ↥T),
      ((c₂ x : ↥(commutator ↥(StatedSp 2 K))) : ↥(StatedSp 2 K)) = e x := fun _ => rfl
  have h₃ : ∀ x : ↥(commutator ↥(StatedSp 2 K)),
      ((c₃ x : ↥H) : GL (Fin 2 ⊕ Fin 2) K) =
        ((x : ↥(StatedSp 2 K)) : GL (Fin 2 ⊕ Fin 2) K) := fun _ => rfl
  have he₁ : ∀ y : ↥⁅T, T⁆,
      ((e₁ y : ↥H) : GL (Fin 2 ⊕ Fin 2) K) =
        ((e ⟨(y : G), Subgroup.commutator_le_self T y.2⟩ : ↥(StatedSp 2 K)) :
          GL (Fin 2 ⊕ Fin 2) K) := by
    intro y
    have hc : ((c₁ y : ↥(commutator ↥T)) : ↥T) =
        ⟨(y : G), Subgroup.commutator_le_self T y.2⟩ := by
      apply Subtype.ext
      have hs := h₁ (c₁ y)
      rw [MulEquiv.symm_apply_apply] at hs
      exact hs.symm
    calc ((e₁ y : ↥H) : GL (Fin 2 ⊕ Fin 2) K)
        = ((c₃ (c₂ (c₁ y)) : ↥H) : GL (Fin 2 ⊕ Fin 2) K) := by
          simp only [e₁, MulEquiv.trans_apply]
      _ = ((c₂ (c₁ y) : ↥(commutator ↥(StatedSp 2 K))) : GL (Fin 2 ⊕ Fin 2) K) := h₃ _
      _ = ((e (c₁ y) : ↥(StatedSp 2 K)) : GL (Fin 2 ⊕ Fin 2) K) := by rw [h₂]
      _ = ((e ⟨(y : G), Subgroup.commutator_le_self T y.2⟩ : ↥(StatedSp 2 K)) :
            GL (Fin 2 ⊕ Fin 2) K) := by rw [hc]
  have hSp4 : CFSG.IsQuasisimple ↥(commutator ↥T) :=
    (CFSG.RankThree.PartOne.derived_of_mulEquiv_sympFour
      (e.trans (CFSG.SeitzReduction.F4Pilot.sp4EquivSympFour hK))).1
  have hqL : CFSG.IsQuasisimple ↥⁅T, T⁆ :=
    CFSG.LocalCores.isQuasisimple_of_mulEquiv c₁.symm hSp4
  have hIsQ : CFSG.Assembly.IsQuasisimple ↥⁅T, T⁆ :=
    ⟨hqL.1.commutator_eq_top, hqL.2.1⟩
  have hA₆ : IsSimpleGroup ↥(alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨eRH⟩ := nonempty_largeEvenProj_equiv_of_card_two hK H
  obtain ⟨eR⟩ := nonempty_b2der_equiv_alternatingGroup hK
  have hSimpleR : IsSimpleGroup (LargeEvenProj H) := eR.isSimpleGroup
  let eA₆ : ↥⁅T, T⁆ ≃* ↥(alternatingGroup (Fin 6)) := e₁.trans (eRH.symm.trans eR)
  have hSimpleL : IsSimpleGroup ↥⁅T, T⁆ := eA₆.isSimpleGroup
  have : Group.IsPerfect ↥⁅T, T⁆ := hqL.1
  have hnabL : ∃ a b : ↥⁅T, T⁆, a * b ≠ b * a := by
    by_contra h
    push Not at h
    exact Group.IsPerfect.not_isMulCommutative _ ⟨⟨h⟩⟩
  have hnabR : ∃ a b : LargeEvenProj H, a * b ≠ b * a :=
    exists_noncomm_of_mulEquiv' (e₁.trans eRH.symm) hnabL
  have := hSimpleL
  have hcenterL : Subgroup.center ↥⁅T, T⁆ = ⊥ :=
    GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnabL
  have hscalarsH : (LargeEvenScalars (Fin 2 ⊕ Fin 2) K).subgroupOf H = ⊥ := by
    rw [largeEvenScalars_eq_bot hK, Subgroup.bot_subgroupOf]
  have hmapθ : (Subgroup.center ↥⁅T, T⁆).map e₁.toMonoidHom =
      (LargeEvenScalars (Fin 2 ⊕ Fin 2) K).subgroupOf H := by
    rw [hcenterL, hscalarsH, Subgroup.map_bot]
  let θ : ↥⁅T, T⁆ ⧸ Subgroup.center ↥⁅T, T⁆ ≃* LargeEvenProj H :=
    QuotientGroup.congr (Subgroup.center ↥⁅T, T⁆)
      ((LargeEvenScalars (Fin 2 ⊕ Fin 2) K).subgroupOf H) e₁ hmapθ
  have hθ : ∀ y : ↥⁅T, T⁆, θ (QuotientGroup.mk y) = QuotientGroup.mk (e₁ y) :=
    fun y => QuotientGroup.congr_mk _ _ _ _ y
  refine ⟨hIsQ, ?_⟩
  refine ⟨hqL.1.commutator_eq_top, ⟨⟨.B2der, 0, 1⟩, ⟨le_rfl, rfl, rfl⟩, ?_⟩⟩
  refine ⟨K, inferInstance, inferInstance, hK, ?_⟩
  refine ⟨hSimpleR, hnabR, θ, ?_, ?_⟩
  · simp [GGChevStTag]
  · intro α hα
    obtain ⟨t, htT, htα⟩ := hα
    let A : GL (Fin 2 ⊕ Fin 2) K :=
      ((e ⟨t, htT⟩ : ↥(StatedSp 2 K)) : GL (Fin 2 ⊕ Fin 2) K)⁻¹
    have hA_mem : A ∈ LargeEvenSpGroup K 2 :=
      (LargeEvenSpGroup K 2).inv_mem (e ⟨t, htT⟩).2
    have hA : A ∈ LargeEvenGSpSet K 2 :=
      ⟨1, one_ne_zero, by rw [one_smul]; exact spForm_of_mem_spGroup hA_mem⟩
    have hSp_conj : (LargeEvenSpGroup K 2).map (MulAut.conj A).toMonoidHom =
        LargeEvenSpGroup K 2 := by
      ext x
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (LargeEvenSpGroup K 2).mul_mem
          ((LargeEvenSpGroup K 2).mul_mem hA_mem hy) ((LargeEvenSpGroup K 2).inv_mem hA_mem)
      · intro hx
        refine ⟨A⁻¹ * x * A, ?_, ?_⟩
        · exact (LargeEvenSpGroup K 2).mul_mem
            ((LargeEvenSpGroup K 2).mul_mem ((LargeEvenSpGroup K 2).inv_mem hA_mem) hx) hA_mem
        · change MulAut.conj A (A⁻¹ * x * A) = x
          rw [MulAut.conj_apply]; group
    have hmapH : H.map (MulAut.conj A).toMonoidHom = H := by
      show (⁅LargeEvenSpGroup K 2, LargeEvenSpGroup K 2⁆).map
        (MulAut.conj A).toMonoidHom = ⁅LargeEvenSpGroup K 2, LargeEvenSpGroup K 2⁆
      rw [Subgroup.map_commutator, hSp_conj]
    let cH : ↥H ≃* ↥H :=
      (H.equivMapOfInjective (MulAut.conj A).toMonoidHom (MulEquiv.injective _)).trans
        (MulEquiv.subgroupCongr hmapH)
    have hcH : ∀ h : ↥H,
        ((cH h : ↥H) : GL (Fin 2 ⊕ Fin 2) K) = A * (h : GL (Fin 2 ⊕ Fin 2) K) * A⁻¹ := by
      intro h
      change (MulAut.conj A) (h : GL (Fin 2 ⊕ Fin 2) K) = A * (h : GL _ K) * A⁻¹
      rw [MulAut.conj_apply]
    let φ : MulAut (LargeEvenProj H) :=
      QuotientGroup.congr ((LargeEvenScalars (Fin 2 ⊕ Fin 2) K).subgroupOf H)
        ((LargeEvenScalars (Fin 2 ⊕ Fin 2) K).subgroupOf H) cH (by rw [hscalarsH, Subgroup.map_bot])
    have hφmem : φ ∈ LargeEvenMatConjImage (LargeEvenProjMk H) (LargeEvenGSpSet K 2) := by
      refine ⟨A, hA, fun h h' hh' => ?_⟩
      have hcHeq : cH h = h' := by
        apply Subtype.ext
        rw [hcH, hh']
      have : φ (LargeEvenProjMk H h) = LargeEvenProjMk H (cH h) :=
        QuotientGroup.congr_mk _ _ _ _ h
      rw [this, hcHeq]
    refine ⟨φ, hφmem, fun y => ?_⟩
    have hKey : cH (e₁ y) = e₁ (α y) := by
      apply Subtype.ext
      rw [hcH, he₁ y, he₁ (α y)]
      have h1 : (⟨((α y : ↥⁅T, T⁆) : G), Subgroup.commutator_le_self T (α y).2⟩ : ↥T) =
          (⟨t, htT⟩ : ↥T)⁻¹ * ⟨(y : G), Subgroup.commutator_le_self T y.2⟩ * ⟨t, htT⟩ := by
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        exact htα y
      rw [h1, map_mul, map_mul, map_inv]
      rfl
    have hφθ : φ (QuotientGroup.mk (e₁ y)) = QuotientGroup.mk (cH (e₁ y)) :=
      QuotientGroup.congr_mk _ _ _ _ (e₁ y)
    rw [hθ y, hφθ, hKey, hθ (α y)]

end CFSG.StandardType
