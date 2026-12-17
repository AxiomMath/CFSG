module

public import CFSG.LocalAnalysis.AGLEmbedding.PhaseThreeConfig
public import CFSG.LocalAnalysis.AGLEmbedding.TheoremZAux
public import CFSG.LocalAnalysis.AGLEmbeddingD2.NoXBlock
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.AGLEmbedding CFSG.AGLEmbeddingD2

variable {G : Type} [Group G] [Finite G]

theorem index_sup_eq_index_inf {L T : Subgroup G} (hTL : T ≤ Subgroup.normalizer (L : Set G)) :
    (T.subgroupOf (L ⊔ T)).index = ((L ⊓ T).subgroupOf L).index := by
  have hprod := card_sup_mul_card_inf_of_normalizes hTL
  rw [sup_comm, inf_comm] at hprod
  have h1 : Nat.card T * (T.subgroupOf (L ⊔ T)).index = Nat.card (L ⊔ T : Subgroup G) := by
    rw [← Subgroup.card_mul_index (T.subgroupOf (L ⊔ T)),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv]
  have h2 : Nat.card (L ⊓ T : Subgroup G) * ((L ⊓ T).subgroupOf L).index = Nat.card L := by
    rw [← Subgroup.card_mul_index ((L ⊓ T).subgroupOf L),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
  have hT : 0 < Nat.card T := Nat.card_pos
  have hLT : 0 < Nat.card (L ⊓ T : Subgroup G) := Nat.card_pos
  rw [← h1, ← h2] at hprod
  have : Nat.card T * Nat.card (L ⊓ T : Subgroup G) * (T.subgroupOf (L ⊔ T)).index =
      Nat.card T * Nat.card (L ⊓ T : Subgroup G) * ((L ⊓ T).subgroupOf L).index := by
    linarith [hprod]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hT hLT) this

theorem not_two_dvd_index_sup_of_inf {L T : Subgroup G}
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) (hsyl : ¬ 2 ∣ ((L ⊓ T).subgroupOf L).index) :
    ¬ 2 ∣ (T.subgroupOf (L ⊔ T)).index := by
  rwa [index_sup_eq_index_inf hTL]

omit [Finite G] in
theorem le_of_le_sup_of_isShort2 {L T Y : Subgroup G} (hT2 : IsPGroup 2 T)
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) (hYD : Y ≤ L ⊔ T)
    (hY : ∀ (N : Subgroup Y) [N.Normal], IsPGroup 2 (Y ⧸ N) → N = ⊤) : Y ≤ L := by
  have hLn : (L.subgroupOf (L ⊔ T)).Normal := normal_subgroupOf_sup_of_le_normalizer_left hTL
  have hpow : ∀ y ∈ L ⊔ T, ∃ k : ℕ, y ^ 2 ^ k ∈ L := by
    intro y hy
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left L T hTL] at hy
    obtain ⟨l, hl, t, ht, rfl⟩ := hy
    obtain ⟨k, hk⟩ := hT2 ⟨t, ht⟩
    have htk : t ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    refine ⟨k, ?_⟩
    have h := mul_pow_mul_inv_mem hl (hTL ht) (2 ^ k)
    rwa [htk, inv_one, mul_one] at h
  set N : Subgroup Y := L.subgroupOf Y with hN
  have hNn : N.Normal := by
    refine ⟨fun n hn y => ?_⟩
    have hyD : (y : G) ∈ L ⊔ T := hYD y.2
    have hn' : (n : G) ∈ L := hn
    have h := hLn.conj_mem ⟨n, (le_sup_left : L ≤ L ⊔ T) hn'⟩ hn' ⟨y, hyD⟩
    simpa [hN, Subgroup.mem_subgroupOf] using h
  have h2 : IsPGroup 2 (Y ⧸ N) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hpow y (hYD y.2)
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    simpa [hN, Subgroup.mem_subgroupOf] using hk
  have hNtop := hY N h2
  intro y hy
  have : (⟨y, hy⟩ : Y) ∈ N := hNtop ▸ Subgroup.mem_top _
  simpa [hN, Subgroup.mem_subgroupOf] using this

theorem le_of_normal_block_of_local (hglob : AGLGlobal G) (hCGT : AschbacherLocalCGTBlock)
    (hD2 : NoXBlockFor G) {M H L T : Subgroup G} (hM : GLBIsMaxTwoLocal M) (hHM : ¬ H ≤ M)
    (hLM : L ≤ M) (hLn : (L.subgroupOf M).Normal) (hTM : T ≤ M) (hT2 : IsPGroup 2 T)
    (hQT : pCoreOf 2 M ≤ T) (hTL : T ≤ Subgroup.normalizer (L : Set G))
    (hsyl : ¬ 2 ∣ ((L ⊓ T).subgroupOf L).index)
    (hloc : ∀ C : Subgroup G, C ≤ T → C ≠ ⊥ → (C.subgroupOf T).Characteristic →
      Subgroup.normalizer (C : Set G) ≤ H) :
    L ≤ H := by
  set D := L ⊔ T with hD
  have hDM : D ≤ M := sup_le hLM hTM
  have hTD : ¬ 2 ∣ (T.subgroupOf D).index := not_two_dvd_index_sup_of_inf hTL hsyl
  have hLnD : (L.subgroupOf D).Normal := normal_subgroupOf_sup_of_le_normalizer_left hTL
  have hDtop : D ≠ ⊤ := fun htop => hHM ((top_le_iff.mp (htop ▸ hDM) : M = ⊤) ▸ le_top)
  have hK : Open.IsKGroup ↥D :=
    isKGroup_of_catalogSimpleSections (catalogSimpleSections_of_isKProper hglob.kProper D hDtop)
  have hQD : pCoreOf 2 M ≤ D := hQT.trans le_sup_right
  have hQcore : pCoreOf 2 M ≤ pCoreOf 2 D :=
    CFSG.RankThreeCoreUniqueness.Helpers.normal_pGroup_le_pCoreOf 2 _ _ hQD
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hQD).mpr
        (hDM.trans (CFSG.RankThreeCoreUniqueness.Helpers.localGroup_le_normalizer_pCoreOf 2 M)))
      (CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_isPGroup 2 M)
  have hcharM : CharTwo M := hglob.charTwo M hM.1
  have hchar : CharTwo D := fun x hx =>
    hQcore (hcharM ⟨hDM hx.1, Subgroup.centralizer_le hQcore hx.2⟩)
  have hcgs : cgsIn D T = D := by
    by_contra hne
    obtain ⟨Y, hYD, hYsub, hYX, -⟩ := hCGT G D T hK hchar ⟨le_sup_right, hT2, hTD⟩ hne
    have hYL : Y ≤ L := le_of_le_sup_of_isShort2 hT2 hTL hYD hYX.1.1
    have hYsubL : IsSubnormal Y L := by
      have h := RankThreeUC.S15.GN15.isSubnormal_inf_normal hYsub le_sup_left hLnD
      rwa [inf_eq_left.mpr hYL] at h
    exact hD2 M Y hM (hYL.trans hLM) (StandardType.TableCRes.isSubnormal_of_normal_trans hYsubL hLM hLn) hYX
  calc L ≤ D := le_sup_left
    _ = cgsIn D T := hcgs.symm
    _ ≤ H := iSup_le fun C => iSup_le fun hCT => iSup_le fun hC => iSup_le fun hchC =>
        inf_le_right.trans (hloc C hCT hC hchC)

end CFSG.LocalAnalysis.RankThreeTheoremC
