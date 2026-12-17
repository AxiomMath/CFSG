module

public import CFSG.Quasithin.Background.RonanF615
public import CFSG.Open.GeneralizedFittingSelfCentralizingMilestoneDefs
public import CFSG.LocalAnalysis.SectionRank.SubgroupRank
public import CFSG.LocalAnalysis.SectionRank.GroupRankTransport
public import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.LocalAnalysis.ComponentClassification.LocalComponents
public import CFSG.RankThree.PartTwo.Sec4.Item413Eigen
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.Quasithin.RonanF615

open CFSG.Open

theorem exists_isSection_mulEquiv {X D : Type*} [Group X] [Group D] (φ : X →* D)
    (hφ : Function.Surjective φ) (K : Subgroup D) :
    ∃ (H N : Subgroup X) (_ : (N.subgroupOf H).Normal),
      Nonempty (↥K ⧸ Subgroup.center ↥K ≃* ↥H ⧸ N.subgroupOf H) := by
  obtain ⟨H, N, hN, ⟨e⟩⟩ := exists_section_mulEquiv φ hφ K
  have h : (N.map H.subtype).subgroupOf H = N :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective N
  have : ((N.map H.subtype).subgroupOf H).Normal := by rw [h]; exact hN
  exact ⟨H, N.map H.subtype, inferInstance, ⟨e.trans (QuotientGroup.quotientMulEquivOfEq h.symm)⟩⟩

theorem genFittingLayer_eq_top {R : Type*} [Group R] [IsSimpleGroup R]
    (hnab : ∃ a b : R, a * b ≠ b * a) : CFSG.Open.genFittingLayer R = ⊤ := by
  have hq : CFSG.Open.IsQuasisimple ↥(⊤ : Subgroup R) :=
    CFSG.Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv (HardMathSupport.Solomon.Coordinator.b3Lie_isQuasisimple_of_simple hnab)
  have hc : CFSG.Open.IsComponentOf (⊤ : Subgroup R) ⊤ := ⟨le_rfl, .refl ⊤, hq⟩
  rw [eq_top_iff, CFSG.Open.genFittingLayer.eq_sSup]
  exact le_sSup hc

theorem pRank_three_le_two_of_statedSU {n : ℕ} {X : Type} [Group X] [Finite X]
    (h : ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (2 ^ n) ^ 2 ∧
      Nonempty (X ≃* ↥(CFSG.Open.StatedSU 3 (2 ^ n) K))) : CFSG.pRank 3 X ≤ 2 := by
  obtain ⟨K, hK, hKf, hcard, ⟨e⟩⟩ := h
  have h3K : (3 : K) ≠ 0 := burnside_three_ne_zero_of_card hcard
  rw [CFSG.pRank_congr_of_mulEquiv e 3]
  refine csSup_le' ?_
  rintro r ⟨B, hB, hr⟩
  obtain ⟨hBc, hBe⟩ := (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 B).mp hB
  set E : Subgroup (GL (Fin 3) K) := B.map (CFSG.Open.StatedSU 3 (2 ^ n) K).subtype with hEdef
  have hfin : Finite E := inferInstance
  have hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg _ (congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : B) ⟨y, hy⟩))
  have hexp : ∀ x ∈ E, x ^ 3 = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hBe x hx, map_one]
  have hdet : ∀ x ∈ E, (x : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact CFSG.Open.StatedAPI.det_of_mem_statedSU x.2
  have hbound := CFSG.RankThree.PartTwo.Sec4.card_le_of_det_eq_one h3K (0 : Fin 3) E hcomm hexp
    hdet
  rw [Fintype.card_fin, hEdef,
    Subgroup.card_map_of_injective (CFSG.Open.StatedSU 3 (2 ^ n) K).subtype_injective, hr] at hbound
  have h32 : 3 ^ r ≤ 3 ^ 2 := by simpa using hbound
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h32

theorem false_of_clauseB_simple {X : Type} [Group X] [Finite X] {R : Type} [Group R]
    [IsSimpleGroup R] (hnab : ∃ a b : R, a * b ≠ b * a) {H H₁ H₂ : Subgroup X} {n₁ : ℕ}
    (e : R ≃* ↥H ⧸ Subgroup.center ↥H) (hr : CFSG.pRank 3 ↥H = 3) (hsup : H = H₁ ⊔ H₂)
    (hc₁ : CFSG.Open.IsComponentOf H₁ H) (hc₂ : CFSG.Open.IsComponentOf H₂ H)
    (hs₁ : ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (2 ^ n₁) ^ 2 ∧
      Nonempty (↥H₁ ≃* ↥(CFSG.Open.StatedSU 3 (2 ^ n₁) K))) :
    False := by
  by_cases hne : H₁ = H₂
  · subst hne
    rw [sup_idem] at hsup
    subst hsup
    have := pRank_three_le_two_of_statedSU hs₁
    omega
  · have hle₁ : H₁ ≤ H := hc₁.1
    have hle₂ : H₂ ≤ H := hc₂.1
    have hA₁ := ASVolI.burnside_isComponentOf_subgroupOf hc₁
    have hA₂ := ASVolI.burnside_isComponentOf_subgroupOf hc₂
    have hne' : H₁.subgroupOf H ≠ H₂.subgroupOf H := by
      intro h
      apply hne
      have := Subgroup.subgroupOf_inj.mp h
      rwa [inf_of_le_left hle₁, inf_of_le_left hle₂] at this
    have hcomm := CFSG.ComponentClassification.LocalComponents.commute_of_ne _ _ hA₁ hA₂ hne'
    have hsupA : H₁.subgroupOf H ⊔ H₂.subgroupOf H = ⊤ := by
      apply Subgroup.map_injective H.subtype_injective
      rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
        inf_of_le_left hle₁, inf_of_le_left hle₂, ← hsup, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    set π := QuotientGroup.mk' (Subgroup.center ↥H) with hπ
    set B₁ : Subgroup (↥H ⧸ Subgroup.center ↥H) := (H₁.subgroupOf H).map π with hB₁
    set B₂ : Subgroup (↥H ⧸ Subgroup.center ↥H) := (H₂.subgroupOf H).map π with hB₂
    have hBsup : B₁ ⊔ B₂ = ⊤ := by
      rw [hB₁, hB₂, ← Subgroup.map_sup, hsupA,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have hle : H₁.subgroupOf H ≤ Subgroup.centralizer ((H₂.subgroupOf H : Subgroup ↥H) : Set ↥H) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
    have hBc : ∀ x ∈ B₁, ∀ y ∈ B₂, x * y = y * x := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hba : b * a = a * b := Subgroup.mem_centralizer_iff.mp (hle ha) b hb
      rw [← map_mul, ← map_mul, hba]
    have hQs : IsSimpleGroup (↥H ⧸ Subgroup.center ↥H) := e.symm.isSimpleGroup
    have hnormB : ∀ (B C : Subgroup (↥H ⧸ Subgroup.center ↥H)), B ⊔ C = ⊤ →
        (∀ x ∈ B, ∀ y ∈ C, x * y = y * x) → B.Normal := by
      intro B C hBC hc
      rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hBC]
      refine sup_le Subgroup.le_normalizer fun y hy => Subgroup.centralizer_le_normalizer _ ?_
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      exact hc h hh y hy
    have hB₁n : B₁.Normal := hnormB B₁ B₂ hBsup hBc
    have hB₂n : B₂.Normal :=
      hnormB B₂ B₁ (by rw [sup_comm]; exact hBsup) (fun x hx y hy => (hBc y hy x hx).symm)
    have hnotbot : ∀ {L : Subgroup X}, CFSG.Open.IsComponentOf L H →
        ¬ ((L.subgroupOf H).map π = ⊥) := by
      intro L hL hbot
      rw [Subgroup.map_eq_bot_iff, hπ, QuotientGroup.ker_mk'] at hbot
      refine ASVolI.burnside_not_commutative_of_quasisimple hL.2.2 fun a b => ?_
      have ha : (⟨(a : X), hL.1 a.2⟩ : ↥H) ∈ Subgroup.center ↥H := hbot a.2
      have h1 := Subgroup.mem_center_iff.mp ha ⟨(b : X), hL.1 b.2⟩
      exact Subtype.ext (congrArg (fun z : ↥H => (z : X)) h1.symm)
    have hB₁top : B₁ = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal B₁).resolve_left (hnotbot hc₁)
    have hB₂top : B₂ = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal B₂).resolve_left (hnotbot hc₂)
    have hQc : ∀ a b : ↥H ⧸ Subgroup.center ↥H, a * b = b * a := fun a b =>
      hBc a (by rw [hB₁top]; exact Subgroup.mem_top a) b (by rw [hB₂top]; exact Subgroup.mem_top b)
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    apply e.injective
    rw [map_mul, map_mul]
    exact hQc _ _

end CFSG.Quasithin.RonanF615
