module

public import CFSG.Milestones.ASVolI.A3Aut.Util
public import CFSG.Milestones.ASVolI.A2OddAut
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Ker

public section

namespace CFSG.ASVolI

open CFSG.Open CFSG.GorensteinWalter CFSG.RankThree.PartTwo.KFacts
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open scoped MatrixGroups

section L2Model

variable {K : Type} [Field K]

@[expose] noncomputable def burnsideAut_sl2DiagHom (K : Type) [Field K] : Kˣ →* SL(2, K) where
  toFun l := ⟨!![(l : K), 0; 0, ((l⁻¹ : Kˣ) : K)], by simp [Matrix.det_fin_two_of]⟩
  map_one' := by
    apply Subtype.ext
    change (!![((1 : Kˣ) : K), 0; 0, ((1⁻¹ : Kˣ) : K)] : Matrix (Fin 2) (Fin 2) K) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' l m := by
    apply Subtype.ext
    change (!![((l * m : Kˣ) : K), 0; 0, (((l * m)⁻¹ : Kˣ) : K)] : Matrix (Fin 2) (Fin 2) K) =
      !![(l : K), 0; 0, ((l⁻¹ : Kˣ) : K)] * !![(m : K), 0; 0, ((m⁻¹ : Kˣ) : K)]
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

@[expose] noncomputable def burnsideAut_psl2Diag (K : Type) [Field K] : Subgroup (PSL2 K) :=
  ((psl2QuotientMap K).comp (burnsideAut_sl2DiagHom K)).range

theorem burnsideAut_card_psl2Diag_dvd [Finite K] :
    Nat.card (burnsideAut_psl2Diag K) ∣ Nat.card Kˣ :=
  Subgroup.card_range_dvd _

theorem burnsideAut_card_psl2Diag_odd [Finite K] {n : ℕ} (hn : 1 ≤ n) (hK : Nat.card K = 2 ^ n) :
    Odd (Nat.card (burnsideAut_psl2Diag K)) := by
  classical
  refine Odd.of_dvd_nat ?_ burnsideAut_card_psl2Diag_dvd
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have he : Even (2 ^ n) := (Nat.even_pow' (by omega)).2 even_two
  obtain ⟨k, hk⟩ := he
  exact ⟨k - 1, by omega⟩

theorem burnsideAut_psl2Diag_le_borel : burnsideAut_psl2Diag K ≤ psl2Borel K := by
  rintro _ ⟨l, rfl⟩
  rw [psl2Borel_eq_map]
  refine ⟨burnsideAut_sl2DiagHom K l, ?_, rfl⟩
  exact (sl2_mem_stabilizer_infinity_iff _).2 rfl

theorem burnsideAut_psl2Upper_eq_map :
    psl2UpperUnipotentSubgroup K = (sl2UpperUnipotentSubgroup K).map (psl2QuotientMap K) := by
  rw [psl2UpperUnipotentSubgroup, psl2UpperUnipotentHom, MonoidHom.range_comp]
  rfl

theorem burnsideAut_psl2Borel_eq_sup :
    psl2Borel K = psl2UpperUnipotentSubgroup K ⊔ burnsideAut_psl2Diag K := by
  refine le_antisymm ?_ (sup_le psl2UpperUnipotent_le_borel burnsideAut_psl2Diag_le_borel)
  rw [psl2Borel_eq_map]
  rintro _ ⟨A, hA, rfl⟩
  have h10 : A.val 1 0 = 0 := (sl2_mem_stabilizer_infinity_iff A).1 hA
  have hdet : A.val 0 0 * A.val 1 1 = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two, h10] at h
    simpa using h
  have ha : A.val 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  set a : Kˣ := Units.mk0 (A.val 0 0) ha with haDef
  have hinv : ((a⁻¹ : Kˣ) : K) = A.val 1 1 := by
    rw [Units.val_inv_eq_inv_val, haDef, Units.val_mk0]
    exact inv_eq_of_mul_eq_one_right hdet
  have hAeq : A = sl2UpperUnipotent (A.val 0 1 * A.val 0 0) * burnsideAut_sl2DiagHom K a := by
    apply Subtype.ext
    change A.val = (!![1, A.val 0 1 * A.val 0 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) *
      !![(a : K), 0; 0, ((a⁻¹ : Kˣ) : K)]
    rw [Matrix.mul_fin_two, hinv]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [haDef]
    · have h3 : A.val 0 1 * A.val 0 0 * A.val 1 1 = A.val 0 1 := by rw [mul_assoc, hdet, mul_one]
      simp [h3]
    · simp [h10]
    · simp
  rw [hAeq, map_mul]
  refine Subgroup.mul_mem_sup ?_ ⟨a, rfl⟩
  rw [burnsideAut_psl2Upper_eq_map]
  exact ⟨_, ⟨Multiplicative.ofAdd _, rfl⟩, rfl⟩

theorem burnsideAut_psl2FieldAut_upper (σ : K ≃+* K) (x : K) :
    psl2FieldAut K σ (psl2QuotientMap K (sl2UpperUnipotent x)) =
      psl2QuotientMap K (sl2UpperUnipotent (σ x)) := by
  rw [psl2FieldAut_apply]
  change psl2RingEquiv σ (QuotientGroup.mk' _ _) = QuotientGroup.mk' _ _
  rw [psl2RingEquiv_mk]
  congr 1
  apply Subtype.ext
  show Matrix.map (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) K) σ.toRingHom = !![1, σ x; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem burnsideAut_psl2FieldAut_diag (σ : K ≃+* K) (l : Kˣ) :
    psl2FieldAut K σ (psl2QuotientMap K (burnsideAut_sl2DiagHom K l)) =
      psl2QuotientMap K (burnsideAut_sl2DiagHom K (Units.map (σ : K →* K) l)) := by
  rw [psl2FieldAut_apply]
  change psl2RingEquiv σ (QuotientGroup.mk' _ _) = QuotientGroup.mk' _ _
  rw [psl2RingEquiv_mk]
  congr 1
  apply Subtype.ext
  show Matrix.map (!![(l : K), 0; 0, ((l⁻¹ : Kˣ) : K)] : Matrix (Fin 2) (Fin 2) K) σ.toRingHom =
    !![((Units.map (σ : K →* K) l : Kˣ) : K), 0; 0, (((Units.map (σ : K →* K) l)⁻¹ : Kˣ) : K)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem burnsideAut_map_psl2FieldAut_upper [Finite K] (σ : K ≃+* K) :
    (psl2UpperUnipotentSubgroup K).map (psl2FieldAut K σ).toMonoidHom =
      psl2UpperUnipotentSubgroup K := by
  have hle : ∀ τ : K ≃+* K, (psl2UpperUnipotentSubgroup K).map (psl2FieldAut K τ).toMonoidHom ≤
      psl2UpperUnipotentSubgroup K := by
    intro τ
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_psl2UpperUnipotentSubgroup_iff y).1 hy
    rw [mem_psl2UpperUnipotentSubgroup_iff]
    exact ⟨τ x, burnsideAut_psl2FieldAut_upper τ x⟩
  refine Subgroup.eq_of_le_of_card_ge (hle σ) ?_
  rw [Subgroup.card_map_of_injective (psl2FieldAut K σ).injective]

theorem burnsideAut_map_psl2FieldAut_diag [Finite K] (σ : K ≃+* K) :
    (burnsideAut_psl2Diag K).map (psl2FieldAut K σ).toMonoidHom = burnsideAut_psl2Diag K := by
  have hle : ∀ τ : K ≃+* K, (burnsideAut_psl2Diag K).map (psl2FieldAut K τ).toMonoidHom ≤
      burnsideAut_psl2Diag K := by
    intro τ
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨Units.map (τ : K →* K) l, (burnsideAut_psl2FieldAut_diag τ l).symm⟩
  refine Subgroup.eq_of_le_of_card_ge (hle σ) ?_
  rw [Subgroup.card_map_of_injective (psl2FieldAut K σ).injective]

end L2Model

section InnGeneral

end InnGeneral

section L2Family

open CFSG.Assembly.LowTwoRank

variable {K : Type} [Field K] [Finite K]

theorem burnsideAut_psl2_inn_inf_field :
    (MulAut.conj : PSL2 K →* MulAut (PSL2 K)).range ⊓ (psl2FieldAut K).range = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨hφI, hφΦ⟩
  exact (stdPinnedPSL2_separated (K := K)).field_inter φ hφΦ (innAut_le_range_pglAction K hφI)

theorem burnsideAut_psl2_aut_mem [CharP K 2] (α : MulAut (PSL2 K)) :
    α ∈ (MulAut.conj : PSL2 K →* MulAut (PSL2 K)).range ⊔ (psl2FieldAut K).range := by
  obtain ⟨g, σ, rfl⟩ := CFSG.RankThree.PartTwo.KFacts.exists_pglAction_mul_psl2FieldAut α
  obtain ⟨x, rfl⟩ := CFSG.SignalizerFunctorTheorem.McBride.PSL2Even.toPGL_surjective K g
  rw [pglAction_toPGL]
  exact Subgroup.mul_mem_sup ⟨x, rfl⟩ ⟨σ, rfl⟩

theorem burnsideAut_isPSL_psl2 {n : ℕ} (hn : 2 ≤ n) (hK : Nat.card K = 2 ^ n) :
    CFSG.Quasithin.IsPSL 2 2 n (PSL2 K) := by
  refine ⟨⟨Nat.prime_two, by omega, by omega, ?_, ?_⟩, K, inferInstance, inferInstance, hK,
    ⟨projectiveSpecialLinearGroupEquivStatedProj 2 K⟩⟩
  · intro h
    have h' : 2 ^ n = 2 := (Prod.mk.inj h).2
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · intro h
    have h' : 2 ^ n = 3 := (Prod.mk.inj h).2
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega

theorem burnsideAut_psl2_solvBorel {n : ℕ} (hn : 2 ≤ n) (hK : Nat.card K = 2 ^ n) :
    burnsideAut_SolvBorel (PSL2 K) (psl2UpperUnipotentSubgroup K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB := CFSG.QuasithinUnique.A5.C25.fusionIsBenderGroup_of_isPSL (burnsideAut_isPSL_psl2 hn hK)
  have : Finite (PSL2 K) := inferInstance
  have hs : IsSimpleGroup (PSL2 K) :=
    CFSG.QuasithinUnique.RankOneRecog.isSimpleGroup_of_fusionIsBenderGroup hB
  obtain ⟨Q, hQ⟩ := psl2UpperUnipotent_isSylow K hK
  intro Y hUY hY
  have hYne : Y ≠ ⊤ := by
    rintro rfl
    have h4 : 3 < Nat.card K := by
      rw [hK]
      calc 3 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have := psl2_isPerfect_of_card_gt_three K h4
    have : Group.IsSolvable (PSL2 K) :=
      Group.isSolvable_of_surjective (f := (⊤ : Subgroup (PSL2 K)).subtype) (fun x => ⟨⟨x, trivial⟩, rfl⟩)
    have hc := Group.IsSolvable.commutator_lt_top_of_nontrivial (PSL2 K)
    rw [(inferInstance : Group.IsPerfect (PSL2 K)).commutator_eq_top] at hc
    exact lt_irrefl _ hc
  have h1 := CFSG.QuasithinUnique.Bridge.Over.le_normalizer_of_bender hB Q (hQ ▸ hUY) hYne
  rwa [hQ] at h1

omit [Finite K] in
theorem burnsideAut_psl2_isProjFieldAut (σ : K ≃+* K) :
    ChA.IsProjFieldAut (StatedSL 2 K) σ
      (MulAut.congr (projectiveSpecialLinearGroupEquivStatedProj 2 K) (psl2FieldAut K σ)) := by
  set Φ := projectiveSpecialLinearGroupEquivStatedProj 2 K
  intro g'
  obtain ⟨u, hu⟩ := (specialLinearGroupEquivStatedSL 2 K).surjective g'
  refine ⟨specialLinearGroupEquivStatedSL 2 K (Matrix.SpecialLinearGroup.map (σ : K →+* K) u),
    ?_, ?_⟩
  · rw [← hu]
    apply Units.ext
    rfl
  · rw [← hu]
    have h1 : Φ.symm (QuotientGroup.mk (specialLinearGroupEquivStatedSL 2 K u) :
        StatedProj (StatedSL 2 K)) = QuotientGroup.mk' (Subgroup.center _) u := by
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      rfl
    show Φ (psl2FieldAut K σ (Φ.symm (QuotientGroup.mk (specialLinearGroupEquivStatedSL 2 K u) :
        StatedProj (StatedSL 2 K)))) = _
    rw [h1, psl2FieldAut_apply, psl2RingEquiv_mk]
    rfl

theorem burnsideAut_a315_L2 {G : Type} [Group G] {L T B : Subgroup G}
    (h : CFSG.Quasithin.A315Hyp L T B) {n : ℕ} (hn : 2 ≤ n) (hL : CFSG.Quasithin.IsPSL 2 2 n ↥L) :
    ChA.A315Case5Concrete L T B := by
  have := h.sqtk.finite
  have hLn : L.Normal := burnsideA315x_normal h
  have hLie : CFSG.Quasithin.A315.IsLieChar2 n ↥L := Or.inl hL
  obtain ⟨-, K, _, _, hK, ⟨e₀⟩⟩ := id hL
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Ψ := projectiveSpecialLinearGroupEquivStatedProj 2 K with hΨ
  set U : Subgroup (PSL2 K) := psl2UpperUnipotentSubgroup K with hU
  obtain ⟨Q, hQ⟩ := psl2UpperUnipotent_isSylow K hK
  have hUsyl : CFSG.QuasithinUnique.IsSylowTwoOf U ⊤ := by
    rw [hU, ← hQ]
    exact Quasithin.H13.L32A.C.SkPf.isSylowTwoOf_sylow Q
  obtain ⟨e, he⟩ := Quasithin.Stellmacher.L3YC.exists_iso_sylow_eq (e₀.trans Ψ.symm)
    (burnsideAut_isSylowTwoOf_subgroupOf h.sylow) hUsyl
  have hZ := psl2_center_eq_bot K
  have hcinj := conj_injective_of_center_bot hZ
  set D : Subgroup (PSL2 K) := burnsideAut_psl2Diag K with hD
  have hn1 : 1 ≤ n := by omega
  refine burnsideAut_case5_of_model h n hn hLie e he
    (IM := (MulAut.conj : PSL2 K →* MulAut (PSL2 K)).range) (ΦM := (psl2FieldAut K).range)
    (HM := D.map (MulAut.conj : PSL2 K →* MulAut (PSL2 K))) le_rfl ?_ ?_
    burnsideAut_psl2_inn_inf_field ?_ ?_ (Subgroup.map_le_range _ _) ?_ ?_ ?_ ?_
    (burnsideAut_psl2_solvBorel hn hK) ?_
  ·
    rw [burnsideAut_map_inn_congr]
    exact burnsideAut_inn_le_innDiag ↥L
  ·
    have := normal_range_conj (PSL2 K)
    rw [Subgroup.normalizer_eq_top]
    exact le_top
  ·
    rintro _ ⟨σ, rfl⟩
    exact burnsideAut_mem_normalizer_map_conj (burnsideAut_map_psl2FieldAut_upper σ)
  ·
    rw [range_inf_normalizer_eq _ hcinj, psl2UpperUnipotent_normalizer_eq_borel,
      burnsideAut_psl2Borel_eq_sup, Subgroup.map_sup]
  ·
    refine burnsideAut_map_le_normalizer_map _ ?_
    rw [psl2UpperUnipotent_normalizer_eq_borel]
    exact burnsideAut_psl2Diag_le_borel
  ·
    rw [Subgroup.card_map_of_injective hcinj]
    exact burnsideAut_card_psl2Diag_odd hn1 hK
  ·
    rintro _ ⟨σ, rfl⟩
    exact burnsideAut_mem_normalizer_map_conj (burnsideAut_map_psl2FieldAut_diag σ)
  ·
    intro b _
    exact burnsideAut_psl2_aut_mem _
  ·
    intro ε hε F hF _ _
    obtain ⟨hcyc, hdvd, σ, -, hpin⟩ := burnsideAut_pinned_of_field (psl2FieldAut K)
      (psl2FieldAut_injective K)
      (CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic Nat.prime_two K hK).2 Ψ
      hUsyl burnsideAut_map_psl2FieldAut_upper
      (fun σ mg => ChA.IsProjFieldAut (StatedSL 2 K) σ mg) burnsideAut_psl2_isProjFieldAut ε hε F hF
    refine ⟨hcyc, ?_, Or.inl ⟨K, inferInstance, inferInstance, ε.trans Ψ, σ, hK, hpin⟩⟩
    rwa [(CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic Nat.prime_two K hK).1] at hdvd

end L2Family

end CFSG.ASVolI
