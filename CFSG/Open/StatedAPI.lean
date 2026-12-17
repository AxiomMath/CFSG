module

public import CFSG.Open.StatedDefs

public section

namespace CFSG.Open.StatedAPI

open Matrix

theorem statedScalars_eq_center (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] :
    StatedScalars ι K = Subgroup.center (GL ι K) :=
  GeneralLinearGroup.center_eq_range_scalar.symm

theorem statedSL_eq_ker_det (n : ℕ) (K : Type) [Field K] :
    StatedSL n K = (GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker := by
  have h : {A : GL (Fin n) K | (A : Matrix (Fin n) (Fin n) K).det = 1} =
      ((GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker : Set (GL (Fin n) K)) := by
    ext A
    simp [Units.ext_iff]
  rw [StatedSL, h, Subgroup.closure_eq]

theorem mem_statedSL_iff {n : ℕ} {K : Type} [Field K] {A : GL (Fin n) K} :
    A ∈ StatedSL n K ↔ (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [statedSL_eq_ker_det, MonoidHom.mem_ker]
  simp [Units.ext_iff]

theorem mem_statedSL_of_det {n : ℕ} {K : Type} [Field K] {A : GL (Fin n) K}
    (h : (A : Matrix (Fin n) (Fin n) K).det = 1) : A ∈ StatedSL n K :=
  Subgroup.subset_closure h

theorem det_of_mem_statedSL {n : ℕ} {K : Type} [Field K] {A : GL (Fin n) K}
    (hA : A ∈ StatedSL n K) : (A : Matrix (Fin n) (Fin n) K).det = 1 :=
  mem_statedSL_iff.1 hA

theorem statedSL_eq_range_toGL (n : ℕ) (K : Type) [Field K] :
    StatedSL n K = (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin n) K →* GL (Fin n) K).range := by
  ext A
  rw [mem_statedSL_iff, MonoidHom.mem_range]
  constructor
  · intro hA
    exact ⟨⟨A, hA⟩, Units.ext rfl⟩
  · rintro ⟨B, rfl⟩
    exact B.prop

theorem card_statedSL (n : ℕ) (K : Type) [Field K] :
    Nat.card (StatedSL n K) = Nat.card (SpecialLinearGroup (Fin n) K) := by
  rw [statedSL_eq_range_toGL]
  exact (Nat.card_congr (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).toEquiv).symm

theorem card_statedSL_two (K : Type) [Field K] [Finite K] :
    Nat.card (StatedSL 2 K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  let := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [card_statedSL, Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, Nat.card_eq_fintype_card, show Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) by rw [Nat.mul_sub_one, sq], ← mul_assoc,
    Nat.mul_div_cancel _ (by omega), mul_comm]

theorem card_statedSL_three (K : Type) [Field K] [Finite K] :
    Nat.card (StatedSL 3 K) = Nat.card K ^ 3 * ((Nat.card K ^ 2 - 1) * (Nat.card K ^ 3 - 1)) := by
  let := Fintype.ofFinite K
  rw [card_statedSL, Matrix.card_SL_field, ← Nat.card_eq_fintype_card, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have h1 : 1 ≤ q := by omega
  have hprod : (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) =
      (q - 1) * (q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1))) := by
    have e1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    have e2 : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
    have e3 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e4 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [e1, e2, e3, e4, h1]
    ring
  rw [hprod, Nat.mul_div_cancel_left _ (by omega)]

theorem statedSU_le_statedSL (n q : ℕ) (K : Type) [Field K] : StatedSU n q K ≤ StatedSL n K :=
  (Subgroup.closure_le _).2 fun _ hA => Subgroup.subset_closure hA.1

theorem det_of_mem_statedSU {n q : ℕ} {K : Type} [Field K] {A : GL (Fin n) K}
    (hA : A ∈ StatedSU n q K) : (A : Matrix (Fin n) (Fin n) K).det = 1 :=
  det_of_mem_statedSL (statedSU_le_statedSL n q K hA)

section Projective

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem ker_mk_comp_subtype (H : Subgroup (GL ι K)) :
    ((ProjGenLinGroup.mk : GL ι K →* ProjGenLinGroup ι K).comp H.subtype).ker =
      (StatedScalars ι K).subgroupOf H := by
  rw [← MonoidHom.comap_ker, ProjGenLinGroup.ker_mk, GeneralLinearGroup.center_eq_range_scalar]
  rfl

@[expose] noncomputable def mapMkEquivStatedProj (H : Subgroup (GL ι K)) :
    H.map (ProjGenLinGroup.mk : GL ι K →* ProjGenLinGroup ι K) ≃* StatedProj H :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_mk_comp_subtype H).symm).trans
    ((QuotientGroup.quotientKerEquivRange _).trans
      (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, Subgroup.range_subtype])))).symm

@[simp] theorem coe_mapMkEquivStatedProj_symm_mk (H : Subgroup (GL ι K)) (A : H) :
    ((mapMkEquivStatedProj H).symm (A : StatedProj H) : ProjGenLinGroup ι K) =
      ProjGenLinGroup.mk (A : GL ι K) :=
  rfl

@[simp] theorem mapMkEquivStatedProj_mk (H : Subgroup (GL ι K)) (A : H) :
    mapMkEquivStatedProj H ⟨ProjGenLinGroup.mk (A : GL ι K), Subgroup.mem_map_of_mem _ A.2⟩ =
      (A : StatedProj H) := by
  rw [← MulEquiv.eq_symm_apply]
  exact Subtype.ext (coe_mapMkEquivStatedProj_symm_mk H A).symm

theorem statedProj_mk_eq_iff (Hg : Subgroup (GL ι K)) (x y : Hg) :
    (QuotientGroup.mk x : StatedProj Hg) = QuotientGroup.mk y ↔
      ∃ u : Kˣ, ((y : GL ι K) : Matrix ι ι K) =
        ((x : GL ι K) : Matrix ι ι K) * ((u : K) • (1 : Matrix ι ι K)) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h1 : (y : GL ι K) = (x : GL ι K) * Matrix.GeneralLinearGroup.scalar ι u := by
      rw [hu]; simp
    have h2 := congrArg (fun g : GL ι K => (g : Matrix ι ι K)) h1
    simp only [Units.val_mul] at h2
    rw [h2, Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.smul_one_eq_diagonal]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h1 : (x : GL ι K) * Matrix.GeneralLinearGroup.scalar ι u = (y : GL ι K) := by
      apply Units.ext
      simp only [Units.val_mul]
      rw [hu, Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.smul_one_eq_diagonal]
    have h2 : ((x⁻¹ * y : Hg) : GL ι K) = (x : GL ι K)⁻¹ * (y : GL ι K) := by simp
    rw [h2, ← h1, inv_mul_cancel_left]

theorem statedScalars_subgroupOf_le_center (H : Subgroup (GL ι K)) :
    (StatedScalars ι K).subgroupOf H ≤ Subgroup.center H := by
  intro x hx
  rw [Subgroup.mem_subgroupOf, statedScalars_eq_center] at hx
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subtype.ext (Subgroup.mem_center_iff.mp hx g)

end Projective

@[expose] def gramIsometry {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (J : Matrix ι ι K) : Subgroup (GL ι K) where
  carrier := {A | (A : Matrix ι ι K)ᵀ * J * (A : Matrix ι ι K) = J}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, transpose_mul] at hA hB ⊢
    calc (B : Matrix ι ι K)ᵀ * (A : Matrix ι ι K)ᵀ * J * ((A : Matrix ι ι K) * B)
        = (B : Matrix ι ι K)ᵀ * ((A : Matrix ι ι K)ᵀ * J * (A : Matrix ι ι K)) *
            (B : Matrix ι ι K) := by
          simp only [Matrix.mul_assoc]
      _ = J := by rw [hA, hB]
  inv_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    have h₂ : (A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc ((A⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * J * ((A⁻¹ : GL ι K) : Matrix ι ι K)
        = ((A⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * ((A : Matrix ι ι K)ᵀ * J * (A : Matrix ι ι K)) *
            ((A⁻¹ : GL ι K) : Matrix ι ι K) := by rw [hA]
      _ = ((A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K))ᵀ * J *
            ((A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K)) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = J := by rw [h₂, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem mem_statedSp_iff {n : ℕ} {K : Type} [Field K] {A : GL (Fin n ⊕ Fin n) K} :
    A ∈ StatedSp n K ↔ (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ *
      fromBlocks 0 1 (-1) 0 * (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        fromBlocks 0 1 (-1) 0 := by
  have h : StatedSp n K = gramIsometry (fromBlocks 0 1 (-1) 0) := by
    rw [StatedSp]
    exact Subgroup.closure_eq (gramIsometry _)
  rw [h]
  rfl

theorem scalar_mem_statedSp_iff {n : ℕ} {K : Type} [Field K] (hn : 1 ≤ n) (c : Kˣ) :
    GeneralLinearGroup.scalar (Fin n ⊕ Fin n) c ∈ StatedSp n K ↔ c ^ 2 = 1 := by
  have hconj : (diagonal fun _ : Fin n ⊕ Fin n => (c : K))ᵀ * fromBlocks 0 1 (-1) 0 *
      diagonal (fun _ : Fin n ⊕ Fin n => (c : K)) =
        ((c : K) * c) • fromBlocks (0 : Matrix (Fin n) (Fin n) K) 1 (-1) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  have hu : (c : K) * c = 1 ↔ c ^ 2 = 1 := by
    rw [← Units.val_mul, ← sq, Units.val_eq_one]
  rw [mem_statedSp_iff, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hconj, ← hu]
  constructor
  · intro h
    have h1 := congrFun (congrFun h (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
    simpa [Matrix.fromBlocks_apply₁₂] using h1
  · intro h
    rw [h, one_smul]

theorem statedScalars_subgroupOf_statedSp_eq_bot {n : ℕ} {K : Type} [Field K] [CharP K 2] :
    (StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hg
  rw [Subgroup.mem_bot]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subtype.ext (Units.ext (Matrix.ext fun a => by rcases a with a | a <;> exact a.elim0))
  have hsp : GeneralLinearGroup.scalar (Fin n ⊕ Fin n) c ∈ StatedSp n K := by
    rw [hc]; exact (g : StatedSp n K).2
  have hc1 : c = 1 := by
    apply Units.ext
    have h := congrArg Units.val ((scalar_mem_statedSp_iff hn c).1 hsp)
    rw [Units.val_pow_eq_pow_val, Units.val_one, sq] at h
    rcases mul_self_eq_one_iff.1 h with h1 | h1
    · exact h1
    · rw [h1, CharTwo.neg_eq, Units.val_one]
  apply Subtype.ext
  rw [← hc, hc1, map_one]
  rfl

theorem map_mem_statedSp {n : ℕ} {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {g : GL (Fin n ⊕ Fin n) K} (hg : g ∈ StatedSp n K) :
    GeneralLinearGroup.map φ g ∈ StatedSp n L := by
  rw [mem_statedSp_iff] at hg ⊢
  have hJ : (fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).map φ =
      fromBlocks 0 1 (-1) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, apply_ite φ]
  have h := congrArg (fun M => M.map φ) hg
  simp only [Matrix.map_mul, Matrix.transpose_map, hJ] at h
  exact h

theorem statedClassicalModel_of_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    {t : StatedLieTag} {n p f : ℕ} (h : StatedClassicalModel G t n p f) :
    StatedClassicalModel G' t n p f := by
  obtain ⟨hadm, hmodel⟩ := h
  refine ⟨hadm, ?_⟩
  cases t <;> first
    | exact hmodel
    | (obtain ⟨K, hK, hKf, hcard, ⟨e'⟩⟩ := hmodel
       exact ⟨K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩)
    | (obtain ⟨K, hK, hKf, hcard, b, c, hbc, ⟨e'⟩⟩ := hmodel
       exact ⟨K, hK, hKf, hcard, b, c, hbc, ⟨e.symm.trans e'⟩⟩)

theorem not_dvd_card_statedScalars_subgroupOf {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [Field K] (M : Subgroup (GL ι K)) [Finite M] {d p : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hd : ∀ c : Kˣ, Matrix.GeneralLinearGroup.scalar ι c ∈ M → c ^ d = 1) :
    ¬ p ∣ Nat.card ((StatedScalars ι K).subgroupOf M) := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 x.2
  have hcM : Matrix.GeneralLinearGroup.scalar ι c ∈ M := by
    rw [hc]
    exact x.1.2
  have hxd : x ^ d = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_one, Subgroup.coe_one, ← hc, ← map_pow,
      hd c hcM, map_one]
  exact hpd (hx ▸ orderOf_dvd_of_pow_eq_one hxd)

theorem statedLieAdmissible_G2_two {f : ℕ} (hf : 2 ≤ f) : StatedLieAdmissible .G2 0 2 f := by
  refine ⟨Nat.prime_two, by omega, rfl, ?_⟩
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf

theorem pow_three_eq_one_of_mem_statedScalars {K : Type} [Field K] {z : GL (Fin 3) K}
    (hz : z ∈ StatedScalars (Fin 3) K)
    (hdet : (z : Matrix (Fin 3) (Fin 3) K).det = 1) : z ^ 3 = 1 := by
  obtain ⟨c, rfl⟩ := hz
  have h1 : ((c : K)) ^ 3 = 1 := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
    exact hdet
  rw [← map_pow]
  have h2 : c ^ 3 = 1 := Units.ext (by simpa using h1)
  rw [h2, map_one]

theorem exists_smul_mulVec_of_mk_eq {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K]
    {Q₀ : (σ → K) → K} {A B : StatedOmega Q₀}
    (h : (QuotientGroup.mk A : StatedProj (StatedOmega Q₀)) = QuotientGroup.mk B) :
    ∃ d : K, ∀ x : σ → K, ((A : GL σ K) : Matrix σ σ K) *ᵥ x =
      d • (((B : GL σ K) : Matrix σ σ K) *ᵥ x) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  obtain ⟨u, hu⟩ := (MonoidHom.mem_range).1 h
  have hAB : (A : GL σ K) * Matrix.GeneralLinearGroup.scalar σ u = (B : GL σ K) := by
    rw [hu]; simp
  refine ⟨((u⁻¹ : Kˣ) : K), fun x => ?_⟩
  have : (B : GL σ K) * Matrix.GeneralLinearGroup.scalar σ u⁻¹ = (A : GL σ K) := by
    rw [← hAB, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [← this, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hs : ((Matrix.GeneralLinearGroup.scalar σ u⁻¹ : GL σ K) : Matrix σ σ K) =
      ((u⁻¹ : Kˣ) : K) • (1 : Matrix σ σ K) := by
    ext i j
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hs, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]

theorem statedScalars_subgroupOf_mul_comm {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [Field K] (H : Subgroup (GL ι K)) :
    ∀ x ∈ (StatedScalars ι K).subgroupOf H, ∀ y ∈ (StatedScalars ι K).subgroupOf H,
      x * y = y * x := by
  intro x hx y _
  have hc : (x : GL ι K) ∈ Subgroup.center (GL ι K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  exact Subtype.ext (Subgroup.mem_center_iff.mp hc (y : GL ι K)).symm

theorem not_psl_two_of_statedLieAdmissible_three_one {t : StatedLieTag} {n : ℕ}
    (hadm : StatedLieAdmissible t n 3 1) : ¬ (t = .PSL ∧ n = 2) := by
  rintro ⟨rfl, rfl⟩
  obtain ⟨-, -, -, -, h⟩ := hadm
  exact h (by norm_num)

theorem mem_statedSL_zmod_two {n : ℕ} (g : GL (Fin n) (ZMod 2)) : g ∈ StatedSL n (ZMod 2) := by
  rw [mem_statedSL_iff]
  have h : GeneralLinearGroup.det g = 1 := Subsingleton.elim _ _
  simpa [Units.ext_iff] using h

theorem statedScalars_zmod_two_eq_bot (ι : Type) [Fintype ι] [DecidableEq ι] :
    StatedScalars ι (ZMod 2) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  rw [Subgroup.mem_bot, Subsingleton.elim c 1, map_one]

theorem card_statedSL_three_zmod_two : Nat.card (StatedSL 3 (ZMod 2)) = 168 := by
  rw [card_statedSL_three, Nat.card_zmod]
  rfl

theorem card_statedSL_four_zmod_two : Nat.card (StatedSL 4 (ZMod 2)) = 20160 := by
  rw [card_statedSL, Matrix.card_SL_field, Fin.prod_univ_four, ZMod.card]
  rfl

theorem card_statedSL_five_zmod_two : Nat.card (StatedSL 5 (ZMod 2)) = 9999360 := by
  rw [card_statedSL, Matrix.card_SL_field, Fin.prod_univ_five, ZMod.card]
  rfl

theorem card_statedSL_three_of_card_eq_two {K : Type} [Field K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 3 K) = 168 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  rw [card_statedSL_three, hK]
  rfl

theorem card_statedSL_four_of_card_eq_two {K : Type} [Field K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 4 K) = 20160 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite K
  rw [card_statedSL, Matrix.card_SL_field, Fin.prod_univ_four, ← Nat.card_eq_fintype_card, hK]
  rfl

theorem card_statedSL_five_of_card_eq_two {K : Type} [Field K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 5 K) = 9999360 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite K
  rw [card_statedSL, Matrix.card_SL_field, Fin.prod_univ_five, ← Nat.card_eq_fintype_card, hK]
  rfl

theorem statedScalars_subgroupOf_statedSL_two_eq_bot {K : Type} [Field K] [CharP K 2] :
    (StatedScalars (Fin 2) K).subgroupOf (StatedSL 2 K) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hg
  have hdet := mem_statedSL_iff.1 (hc ▸ (g : StatedSL 2 K).2 :
    GeneralLinearGroup.scalar (Fin 2) c ∈ StatedSL 2 K)
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
    Fin.prod_const] at hdet
  have hc1 : c = 1 := by
    apply Units.ext
    rw [sq] at hdet
    rcases mul_self_eq_one_iff.1 hdet with h1 | h1
    · exact h1
    · rw [h1, CharTwo.neg_eq, Units.val_one]
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hc, hc1, map_one]
  rfl

end CFSG.Open.StatedAPI

end

namespace CFSG.OddTranspositions.PartFour
open CFSG.Open
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] in
public theorem statedScalars_subgroupOf_statedSU_two_eq_bot (q : ℕ) :
    (StatedScalars (Fin 2) F).subgroupOf (StatedSU 2 q F) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : (⟨(x : GL (Fin 2) F), StatedAPI.statedSU_le_statedSL 2 q F x.2⟩ :
      StatedSL 2 F) ∈ (StatedScalars (Fin 2) F).subgroupOf (StatedSL 2 F) :=
    Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 hx)
  rw [StatedAPI.statedScalars_subgroupOf_statedSL_two_eq_bot, Subgroup.mem_bot] at hx'
  exact Subtype.ext (congrArg (fun y : StatedSL 2 F => (y : GL (Fin 2) F)) hx')

end CFSG.OddTranspositions.PartFour

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma56Ns
open CFSG.Open
open Matrix

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma56Ns

namespace CFSG.QuasithinUnique.Unc25Small
open CFSG.Open

public theorem statedClassicalModel_psp_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {n p f : ℕ} (h : StatedClassicalModel Y .PSp n p f) : StatedClassicalModel X .PSp n p f :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv e.symm h

end CFSG.QuasithinUnique.Unc25Small

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public lemma r925_card_sl2 (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  rw [← CFSG.Open.StatedAPI.card_statedSL 2 (ZMod p), CFSG.Open.StatedAPI.card_statedSL_two,
    Nat.card_zmod]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Foote.ModuleExclusions
open Matrix
open CFSG.Open
variable {K : Type} [Field K] [CharP K 5]

omit [CharP K 5] in
public theorem _root_.CFSG.Quasithin.H13.det_eq_one_of_mem_statedSL_ch615 {n : ℕ} {g : GL (Fin n) K} (hg : g ∈ StatedSL n K) :
    (g : Matrix (Fin n) (Fin n) K).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL hg

end CFSG.HardMathSupport.Foote.ModuleExclusions

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg
open CFSG.Open
open Subgroup

public theorem k330c_pow_card_scalar {K : Type} [Field K] {n : ℕ} {c : Kˣ}
    (hc : Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ StatedSL n K) : c ^ n = 1 := by
  have hdet := CFSG.Open.StatedAPI.det_of_mem_statedSL hc
  rw [← Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
  exact Units.ext (by simpa using hdet)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TwE6Three
open CFSG
open Matrix
open CFSG.Open
open scoped Pointwise commutatorElement Matrix MatrixGroups
set_option linter.unusedSectionVars false

public theorem dvd_card_SL3 {F : Type} [Field F] [Finite F] {p : ℕ} (h : p ∣ Nat.card F ^ 3 - 1) :
    p ∣ Nat.card (SL(3, F)) := by
  rw [← CFSG.Open.StatedAPI.card_statedSL, CFSG.Open.StatedAPI.card_statedSL_three]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TwE6Three

namespace CFSG.Quasithin.R3c23
open CFSG.Open
open scoped commutatorElement

end CFSG.Quasithin.R3c23

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG.Open
variable {K : Type} [Field K] [Finite K]

public theorem card_statedSL_two_four (hK : Nat.card K = 4) : Nat.card (StatedSL 2 K) = 60 := by
  rw [CFSG.Open.StatedAPI.card_statedSL_two, hK]
  norm_num

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp
open CFSG.Open
open scoped TensorProduct Matrix

public theorem _root_.CFSG.Quasithin.H13.A6.A6B51.card_statedSL_three_of_two {F : Type} [Field F] [Finite F] (h : Nat.card F = 2) :
    Nat.card ↥(StatedSL 3 F) = 168 :=
  CFSG.Open.StatedAPI.card_statedSL_three_of_card_eq_two h

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open Matrix
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem _root_.CFSG.GroupTheory.GomiThm45Counterexample.center_statedSL_two_eq_bot_g45ja [CharP K 2] :
    Subgroup.center ↥(StatedSL 2 K) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hzr : (z : GL (Fin 2) K) ∈ (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K).range := by
    rw [← StatedAPI.statedSL_eq_range_toGL]; exact z.2
  obtain ⟨s, hs⟩ := hzr
  have hsc : s ∈ Subgroup.center (SpecialLinearGroup (Fin 2) K) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply SpecialLinearGroup.toGL_injective
    rw [map_mul, map_mul, hs]
    have hg : (SpecialLinearGroup.toGL g : GL (Fin 2) K) ∈ StatedSL 2 K := by
      rw [StatedAPI.statedSL_eq_range_toGL]; exact ⟨g, rfl⟩
    have := Subgroup.mem_center_iff.mp hz ⟨_, hg⟩
    exact congrArg (fun w : ↥(StatedSL 2 K) => (w : GL (Fin 2) K)) this
  obtain ⟨r, hr, hrs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hsc
  rw [Fintype.card_fin] at hr
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hr0 : (r + 1) ^ 2 = 0 := by linear_combination hr + (r + 1) * h2
  have hr1 : r = 1 := by
    have h := pow_eq_zero_iff (two_ne_zero) |>.mp hr0
    have : r = -1 := eq_neg_of_add_eq_zero_left h
    rw [this, CharTwo.neg_eq]
  rw [hr1, map_one] at hrs
  have h1 : s = 1 := Subtype.ext hrs.symm
  rw [h1, map_one] at hs
  rw [Subgroup.mem_bot]
  exact Subtype.ext hs.symm

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
variable {Q : Type} {Q' : Type} [Group Q] [Group Q']

public theorem stated_psl_congr (e : Q ≃* Q') {n p f : ℕ}
    (h : CFSG.Open.StatedClassicalModel Q .PSL n p f) :
    CFSG.Open.StatedClassicalModel Q' .PSL n p f :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv e h

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open Matrix

public theorem s16h_subsingleton_statedSL_le_one {n : ℕ} (hn : n ≤ 1) (K : Type) [Field K] :
    Subsingleton ↥(StatedSL n K) := by
  have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  rw [CFSG.Open.StatedAPI.statedSL_eq_range_toGL]
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp a.2
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp b.2
  exact Subtype.ext (by rw [← hx, ← hy, Subsingleton.elim x y])

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen
open CFSG.Open
open Matrix
variable {n : ℕ} {K : Type} [Field K]

public theorem normalizer_statedSL (A : GL (Fin n) K) :
    A ∈ Subgroup.normalizer (StatedSL n K : Set (GL (Fin n) K)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · intro hk
    apply CFSG.Open.StatedAPI.mem_statedSL_of_det
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, CFSG.Open.StatedAPI.det_of_mem_statedSL hk,
      mul_one, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  · intro hk
    apply CFSG.Open.StatedAPI.mem_statedSL_of_det
    have h := CFSG.Open.StatedAPI.det_of_mem_statedSL hk
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, one_mul] at h
    exact h

end CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3.LinThree
open CFSG.Open
open CFSG.Open.StatedAPI

public theorem scalar_pow_four_eq_one {K : Type} [Field K] (c : Kˣ)
    (hc : Matrix.GeneralLinearGroup.scalar (Fin 4) c ∈ StatedSL 4 K) : c ^ 4 = 1 := by
  have h := det_of_mem_statedSL hc
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal] at h
  apply Units.ext
  simpa using h

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3.LinThree

namespace CFSG.GroupTheory
open CFSG.Open
open scoped Matrix

public theorem card_statedSL_two_eq_six_ba3s {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2) : Nat.card ↥(StatedSL 2 K) = 6 := by
  rw [CFSG.Open.StatedAPI.card_statedSL_two, hK]
  norm_num

end CFSG.GroupTheory

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16t3_cardSL_seven {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 7 K) = 163849992929280 := by
  have : Fintype K := Fintype.ofFinite K
  rw [CFSG.Open.StatedAPI.card_statedSL, Matrix.card_SL_field, Fin.prod_univ_seven,
    ← Nat.card_eq_fintype_card, hK]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16t3_cardSL_six {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 6 K) = 20158709760 := by
  have : Fintype K := Fintype.ofFinite K
  rw [CFSG.Open.StatedAPI.card_statedSL, Matrix.card_SL_field, Fin.prod_univ_six,
    ← Nat.card_eq_fintype_card, hK]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.QuasithinUnique.Unc25Small
open CFSG.Open

public theorem statedClassicalModel_psl_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {n p f : ℕ} (h : StatedClassicalModel Y .PSL n p f) : StatedClassicalModel X .PSL n p f :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv e.symm h

end CFSG.QuasithinUnique.Unc25Small

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open scoped Matrix commutatorElement

public theorem k328r2p_commutator_mem {F : Type} [Field F] (A B : GL (Fin 3) F) :
    ⁅A, B⁆ ∈ StatedSL 3 F := by
  rw [StatedAPI.statedSL_eq_ker_det, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16t3_special_statedSL_three_zmod_two_eq_top :
    StatedSL 3 (ZMod 2) = ⊤ := by
  have hK : Nat.card (ZMod 2) = 2 := by simp
  have : Subsingleton (ZMod 2)ˣ :=
    (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_units, hK])).1
  refine eq_top_iff.mpr fun A _ => CFSG.Open.StatedAPI.mem_statedSL_iff.mpr ?_
  have h : Matrix.GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
  simpa [Units.ext_iff] using h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma26Ns
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem wp1_det_eq_one_of_mem {K : Type} [Field K] {g : GL (Fin 2) K}
    (hg : g ∈ StatedSL 2 K) : (g : Matrix (Fin 2) (Fin 2) K).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL hg

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma26Ns

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
variable {K : Type} [Field K] [Finite K] {n : ℕ} {p : ℕ} [hp : Fact p.Prime]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.heisAR_not_dvd_card_scalars (hn : 0 < n) (hg : ¬ p ∣ Nat.gcd n (Nat.card K - 1)) :
    ¬ p ∣ Nat.card ((StatedScalars (Fin n) K).subgroupOf (StatedSL n K)) := by
  intro hd
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨c, hc⟩ : ((z : StatedSL n K) : GL (Fin n) K) ∈ StatedScalars (Fin n) K := z.2
  have hdet : (Matrix.GeneralLinearGroup.det ((z : StatedSL n K) : GL (Fin n) K) : K) = 1 :=
    CFSG.Open.StatedAPI.det_of_mem_statedSL (z : StatedSL n K).2
  rw [← hc, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
  have hcn : c ^ n = 1 := Units.ext (by simpa using hdet)
  have hscal : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) (R := K)) := by
    intro a b hab
    have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩) hab
    exact Units.ext (by simpa [Matrix.GeneralLinearGroup.scalar] using this)
  have hzp : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  have hcp : c ^ p = 1 := by
    apply hscal
    rw [map_pow, map_one, hc]
    exact congrArg (fun w : (StatedScalars (Fin n) K).subgroupOf (StatedSL n K) =>
      ((w : StatedSL n K) : GL (Fin n) K)) hzp
  have hc1 : c ≠ 1 := by
    intro h
    apply (hz ▸ (hp.out.one_lt.ne' : p ≠ 1) : orderOf z ≠ 1)
    have : z = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← hc, h, map_one]
      rfl
    rw [this, orderOf_one]
  have hord : orderOf c = p := orderOf_eq_prime hcp hc1
  apply hg
  refine Nat.dvd_gcd ?_ ?_
  · rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hcn
  · rw [← hord, ← Nat.card_units]
    exact orderOf_dvd_natCard c

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.PSLCross
open CFSG.Open
open CFSG.Open.StatedAPI
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem index_statedSL_dvd (n : ℕ) : (StatedSL n F).index ∣ Nat.card F - 1 := by
  rw [statedSL_eq_ker_det, Subgroup.index_ker, ← Nat.card_units]
  exact Subgroup.card_subgroup_dvd_card _

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.PSLCross

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open scoped Matrix commutatorElement

public theorem k328r2p_of_mem_sp {F : Type} [Field F] {A : GL (Fin 3 ⊕ Fin 3) F}
    {X Y : Matrix (Fin 3) (Fin 3) F}
    (hA : (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) = Matrix.fromBlocks X 0 0 Y)
    (h : A ∈ StatedSp 3 F) : Xᵀ * Y = 1 := by
  rw [StatedAPI.mem_statedSp_iff, hA] at h
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h
  exact h.1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open
open scoped Matrix commutatorElement

public theorem k328r2f_mem_sp {F : Type} [Field F] {A : GL (Fin 3 ⊕ Fin 3) F}
    {X Y : Matrix (Fin 3) (Fin 3) F}
    (hA : (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) = Matrix.fromBlocks X 0 0 Y)
    (h : Xᵀ * Y = 1) : A ∈ StatedSp 3 F := by
  rw [StatedAPI.mem_statedSp_iff, hA]
  have hYX : Yᵀ * X = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h, hYX]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.Quasithin.H13.Prop329.Lie
open CFSG.Open
open scoped Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem _root_.CFSG.QuasithinUnique.Lin2.OddRank.det_eq_one_of_mem_sl {γ : GL (Fin 3) K} (hγ : γ ∈ StatedSL 3 K) :
    (γ : Matrix (Fin 3) (Fin 3) K).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL hγ

end CFSG.Quasithin.H13.Prop329.Lie

namespace CFSG.Quasithin.C124
open CFSG.Open

public theorem card_statedSL_five_two {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 5 K) = 9999360 :=
  CFSG.Open.StatedAPI.card_statedSL_five_of_card_eq_two hK

end CFSG.Quasithin.C124

namespace CFSG.ASVolI
open CFSG.Open
variable {F : Type} [Field F]

public theorem burnsideB4h_det_of_mem (B : ↥(StatedSL 2 F)) :
    ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSL B.2

end CFSG.ASVolI

namespace CFSG.Quasithin.C124
open CFSG.Open

public theorem card_statedSL_four_two {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (StatedSL 4 K) = 20160 :=
  CFSG.Open.StatedAPI.card_statedSL_four_of_card_eq_two hK

end CFSG.Quasithin.C124

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs1315
open CFSG.Open
open Matrix
variable {F : Type} [Field F]

public theorem _root_.CFSG.ComponentClassification.HarrisLit.L3U3.statedSL_two_normal : (StatedSL 2 F).Normal := by
  rw [StatedAPI.statedSL_eq_ker_det]
  exact MonoidHom.normal_ker _

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs1315

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3
open CFSG.Open

public theorem I294Large.sq_eq_one_of_mem_scalars_statedSp {n : ℕ} (hn : 1 ≤ n) {F : Type} [Field F]
    (g : StatedSp n F)
    (hg : g ∈ (StatedScalars (Fin n ⊕ Fin n) F).subgroupOf (StatedSp n F)) : g ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hg
  have hc2 : c ^ 2 = 1 :=
    (CFSG.Open.StatedAPI.scalar_mem_statedSp_iff hn c).1 (by rw [hc]; exact g.2)
  apply Subtype.ext
  rw [Subgroup.coe_pow, ← hc, ← map_pow, hc2, map_one, Subgroup.coe_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3

namespace CFSG.RankThree.GF2n.Smith81
open CFSG
open CFSG.Open

public theorem eq_one_of_mem_statedSL {K : Type} [Field K] {n : ℕ} (hn : n ≤ 1)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ StatedSL n K) : g = 1 := by
  rw [CFSG.Open.StatedAPI.mem_statedSL_iff] at hg
  interval_cases n
  · exact Subsingleton.elim _ _
  · refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simpa [Matrix.det_fin_one, Matrix.one_apply] using hg

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.Quasithin.B5.Ln
open CFSG.Open
open Matrix

public theorem _root_.CFSG.Quasithin.B5.card_statedSL_three_eq (K : Type) [Field K] [Fintype K] :
    Nat.card ↥(StatedSL 3 K) =
      Fintype.card K ^ 3 * (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 3 - 1) := by
  rw [CFSG.Open.StatedAPI.card_statedSL_three, Nat.card_eq_fintype_card, mul_assoc]

end CFSG.Quasithin.B5.Ln

namespace CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.AutImageStar
open CFSG.Open

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.OE3.statedPSL_of_mulEquiv {G G' : Type} [Group G] [Group G'] {n p f : ℕ} (e : G ≃* G')
    (h : StatedClassicalModel G .PSL n p f) : StatedClassicalModel G' .PSL n p f :=
  CFSG.Open.StatedAPI.statedClassicalModel_of_mulEquiv e h

end CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.AutImageStar

namespace CFSG.LieType.SemisimpleCentralizers.HeldLang
open Matrix
open CFSG.Open
variable {K : Type} [Field K] {d : ℕ}

public theorem suScalars_le_center (S : Subgroup (GL (Fin d) K)) :
    (StatedScalars (Fin d) K).subgroupOf S ≤ Subgroup.center S := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  have hx' : (x : GL (Fin d) K) ∈ Subgroup.center (GL (Fin d) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact Subgroup.mem_subgroupOf.1 hx
  exact Subtype.ext (Subgroup.mem_center_iff.1 hx' y)

end CFSG.LieType.SemisimpleCentralizers.HeldLang

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily
open CFSG.Open
open Subgroup
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.wc85s0_subsingleton_statedSp_zero : Subsingleton (StatedSp 0 K) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := GL (Fin 0 ⊕ Fin 0) K) _ _)⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily

namespace CFSG.Quasithin.H.SL3Pair
open CFSG.Open
open Matrix
open scoped Matrix
variable {K : Type} [Field K]

public theorem mem_statedSL_iff {g : GL (Fin 3) K} :
    g ∈ StatedSL 3 K ↔ (g : Matrix (Fin 3) (Fin 3) K).det = 1 :=
  CFSG.Open.StatedAPI.mem_statedSL_iff

end CFSG.Quasithin.H.SL3Pair

namespace CFSG.Quasithin.H.SU3
open CFSG.Open
open Matrix
open scoped Matrix Pointwise
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem det_of_mem_statedSU {q : ℕ} {l : GL (Fin 3) K} (hl : l ∈ StatedSU 3 q K) :
    (l : Matrix (Fin 3) (Fin 3) K).det = 1 :=
  CFSG.Open.StatedAPI.det_of_mem_statedSU hl

end CFSG.Quasithin.H.SU3

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open Matrix

public theorem mem_statedSL_of_det {F : Type} [Field F] {x : GL (Fin 3) F}
    (hx : (x : Matrix (Fin 3) (Fin 3) F).det = 1) : x ∈ StatedSL 3 F :=
  CFSG.Open.StatedAPI.mem_statedSL_of_det hx

end CFSG.HardMathSupport.Solomon.Coordinator
