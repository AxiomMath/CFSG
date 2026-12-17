module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTen
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineNineConseq
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineFive
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.LocalAnalysis.RankThreeUC.AGL81CNineTen

public section

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.LocalAnalysis.RankThreeUC.S15 Subgroup

variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {p : ℕ} {Q H E : Subgroup G} {k : ℕ}

theorem pRank_starImg_eq (hp : p.Prime) {H A : Subgroup G} (hAH : A ≤ H) :
    CFSG.Open.pRank p (starImg p H A) = CFSG.Open.pRank p A := by
  have : Fact p.Prime := ⟨hp⟩
  have hOcop : ¬ p ∣ Nat.card (primeComplementCore (G := ↥H) p) :=
    (hp.coprime_iff_not_dvd).mp (primeComplementCore_coprime p)
  have hker : ¬ p ∣ Nat.card ↥((A.subgroupOf H) ⊓
      (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)).ker) := by
    rw [QuotientGroup.ker_mk']
    exact fun hdvd => hOcop (hdvd.trans (Subgroup.card_dvd_of_le inf_le_right))
  have hquot : CFSG.Open.pRank p (starImg p H A) = CFSG.Open.pRank p (A.subgroupOf H) :=
    GLTheoremB.MovingAround.Lemma137.pRank_map_eq_of_kernel (p := p) hp
      (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)) (A.subgroupOf H) hker
  have hsub : CFSG.Open.pRank p A = CFSG.Open.pRank p (A.subgroupOf H) := by
    let e : ↥A ≃* ↥(A.subgroupOf H) :=
      ((Subgroup.equivMapOfInjective (A.subgroupOf H) H.subtype H.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hAH))).symm
    calc CFSG.Open.pRank p A
        = CFSG.Open.pRank p (⊤ : Subgroup ↥A) :=
          pRank_subgroup_eq_internal_top p hp.one_lt A
      _ = CFSG.Open.pRank p (⊤ : Subgroup ↥(A.subgroupOf H)) :=
          pRank_top_eq_of_equiv p hp.one_lt e
      _ = CFSG.Open.pRank p (A.subgroupOf H) :=
          (pRank_subgroup_eq_internal_top p hp.one_lt (A.subgroupOf H)).symm
  rw [hquot]
  exact hsub.symm

namespace NineSetting

theorem exists_sylow_nineSetting (h : NineSetting G M p Q H E 2) (hH2 : H ∈ H2Fam M Q)
    (hp : p ∉ sigmaM G M) (hU : NineNineOne M p) :
    ∃ P : Subgroup G, Q ≤ P ∧ NineSetting G M p P H E 2 ∧ H ∈ H2Fam M P ∧
      CFSG.ABGLocalTools.IsSylowOf p P H ∧ P ≤ M ∧ normalizer (P : Set G) ≤ M := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hQinf : Q ≤ H ⊓ M := le_inf h.Q_le_H h.Q_le_M
  have hQp : IsPGroup p (Q.subgroupOf (H ⊓ M)) :=
    (QSet.isPGroup_of_mem h.mem_Q).comap_subtype (K := H ⊓ M)
  obtain ⟨S, hQS⟩ := hQp.exists_le_sylow
  set P : Subgroup G := (S : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype with hPdef
  have hP : CFSG.ABGLocalTools.IsSylowOf p P (H ⊓ M) := ⟨S, hPdef.symm⟩
  have hQP : Q ≤ P := by
    intro q hq
    rw [hPdef]
    exact ⟨⟨q, hQinf hq⟩, hQS (Subgroup.mem_subgroupOf.mpr hq), rfl⟩
  obtain ⟨hPH, hN⟩ := h.isSylowOf_of_NineNineOne hp hU hP
  have hPM : P ≤ M := hP.le.trans inf_le_right
  have hPmem : P ∈ QSet M p := QSet.of_le h.mem_Q hQP hPM hP.isPGroup
  have hHmem : H ∈ HFam M P := ⟨h.ne_top, hPH.le, h.not_le⟩
  have hstdE : IsStdE p 2 M P E := by
    obtain ⟨hk, hEQ, hE, hEc, hΓ⟩ := h.stdE
    exact ⟨hk, hEQ.trans hQP, hE, hEc, hΓ⟩
  have hH2P : H ∈ H2Fam M P := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_H2Fam_iff.mp hH2
    exact mem_H2Fam_iff.mpr ⟨h1, hPH.le, h3, h4⟩
  exact ⟨P, hQP, ⟨h.setting, hPmem, hHmem, hstdE⟩, hH2P, hPH, hPM, hN⟩

theorem pRank_le_of_mem_H2Fam (h : NineSetting G M p Q H E k) (hH2 : H ∈ H2Fam M Q)
    (hp : p ∉ sigmaM G M) :
    CFSG.Open.pRank p H ≤ 3 ∧ (5 < p → CFSG.Open.pRank p H ≤ 2) ∧
      CFSG.Open.pRank 3 H ≤ 3 := by
  have : Fact p.Prime := ⟨h.prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTne : CFSG.pCore 2 ↥H ≠ ⊥ := by
    intro hbot
    have hpcof : pCoreOf 2 H = ⊥ := by
      rw [pCoreOf, hbot, Subgroup.map_bot]
    have hcen : Subgroup.centralizer ((⊥ : Subgroup G) : Set G) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G)
    have hcl := hH2.2.2.2
    rw [hpcof, hcen, inf_top_eq] at hcl
    exact h.not_le (hcl.trans bot_le)
  have htop : IsTwoLocal (⊤ : Subgroup ↥H) := by
    refine ⟨CFSG.pCore 2 ↥H, hTne, CFSG.pCore_isPGroup, ?_⟩
    exact (show ⊤ = Subgroup.normalizer ((CFSG.pCore 2 ↥H : Subgroup ↥H) : Set ↥H) from by
      rw [Subgroup.normalizer_eq_top])
  have hle (q : ℕ) (hq : 1 < q) : CFSG.Open.pRank q H ≤ rankThreeLocalRank q H :=
    (CFSG.SectionRank.pRank_eq_pRank_top_subgroup (p := q) H).le.trans
      (local_pRank_le_localRank (G := ↥H) q hq (⊤ : Subgroup ↥H) htop)
  have h5 := h.nineFive hp
  refine ⟨(hle p h.prime.one_lt).trans h5.2.1.1, ?_, ?_⟩
  · intro hp5
    by_contra hnot
    have h3 : 3 ≤ CFSG.Open.pRank p H := by omega
    have h3' : 3 ≤ rankThreeLocalRank p H := h3.trans (hle p h.prime.one_lt)
    have heq : rankThreeLocalRank p H = 3 := by omega
    exact absurd (h5.2.1.2 heq) (by omega)
  · have h3H : rankThreeLocalRank 3 H ≤ 3 :=
      (UniquenessCase.UCK.twoLocalPrimeRank_subgroup_le' (p := 3) Nat.prime_three H).trans
        ((rankThreeLocalRank_le_evenRank 3 Nat.prime_three (by norm_num)).trans
          (le_of_eq h.setting.standing.rank))
    exact (hle 3 (by norm_num)).trans h3H

theorem le_of_frattini (h : NineSetting G M p Q H E 2) (hU : NineNineOne M p)
    {B U S : Subgroup G} (hBH : B ≤ H) (hUB : U ≤ B) (hUn : (U.subgroupOf B).Normal)
    (hOU : relPPrimeCore p H ≤ U) (hUp : IsPGroup p ↥(starImg p H U))
    (hS : CFSG.ABGLocalTools.IsSylowOf p S B) (hSM : S ≤ M) (hES : E ≤ S) (hEU : E ≤ U) :
    B ≤ M := by
  classical
  have : Fact p.Prime := ⟨h.prime⟩
  have hUH : U ≤ H := hUB.trans hBH
  have hBU : B ≤ normalizer (U : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hUB).mp hUn
  have hS' : CFSG.ABGLocalTools.IsSylowOf p (S ⊓ U) U :=
    hS.inf_of_le_normalizer hUB hBU
  have hF : B ≤ U ⊔ (B ⊓ normalizer ((S ⊓ U) : Set G)) :=
    frattini_le_sup_normalizer (q := p) (H := B) (K := U) (S := S ⊓ U) hUB hBU hS'
  have hUS : U ≤ relPPrimeCore p H ⊔ (S ⊓ U) :=
    le_sup_of_starImg_isPGroup (H := H) (U := U) (S := S) h.prime hUH hOU hUp hS'
  have hEM : E ≤ M := h.stdE.2.1.trans h.Q_le_M
  have hSUM : S ⊓ U ≤ M := inf_le_left.trans hSM
  have hN : normalizer ((S ⊓ U) : Set G) ≤ M :=
    NineNineOne.normalizer_le h.setting.maxLocal hU hEM h.stdE.2.2.1 h.stdE.2.2.2.1
      (by simpa using h.stdE.2.2.2.2) (le_inf hES hEU) hSUM
  have hUM : U ≤ M := hUS.trans (sup_le h.relPPrimeCore_le hSUM)
  exact hF.trans (sup_le hUM (inf_le_right.trans hN))

theorem not_starImg_le_pCore (h : NineSetting G M p Q H E 2) (hp : p ∉ sigmaM G M)
    (hU : NineNineOne M p) : ¬ starImg p H E ≤ CFSG.pCore p (StarGroup p H) := by
  classical
  have : Fact p.Prime := ⟨h.prime⟩
  intro hle
  let R : Subgroup G := ((CFSG.pCore p (StarGroup p H)).comap
    (QuotientGroup.mk' (primeComplementCore (G := ↥H) p))).map H.subtype
  have hRsub : R.subgroupOf H =
      (CFSG.pCore p (StarGroup p H)).comap
        (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)) := by
    dsimp [R]
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  have hRH : R ≤ H := Subgroup.map_subtype_le _
  have hRnorm : (R.subgroupOf H).Normal := by
    rw [hRsub]
    infer_instance
  have hOleR : relPPrimeCore p H ≤ R := by
    rw [relPPrimeCore_eq_map_self h.prime H]
    apply Subgroup.map_mono
    intro x hx
    refine Subgroup.mem_comap.mpr ?_
    have hxO : x ∈ primeComplementCore (G := ↥H) p := hx
    have hx' : x ∈ (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)).ker := by
      rwa [QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker.mp hx']
    exact (CFSG.pCore p (StarGroup p H)).one_mem
  have hstarR : starImg p H R = CFSG.pCore p (StarGroup p H) := by
    change ((R.subgroupOf H).map
      (QuotientGroup.mk' (primeComplementCore (G := ↥H) p))) = CFSG.pCore p (StarGroup p H)
    rw [hRsub, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
  have hUpR : IsPGroup p ↥(starImg p H R) := by
    rw [hstarR]
    exact CFSG.pCore_isPGroup
  have hER : E ≤ R := by
    intro e he
    have heH : e ∈ H := h.stdE.2.1.trans h.Q_le_H he
    have hπ : (QuotientGroup.mk' (primeComplementCore (G := ↥H) p)) ⟨e, heH⟩ ∈
        CFSG.pCore p (StarGroup p H) :=
      hle (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr he))
    exact ⟨⟨e, heH⟩, Subgroup.mem_comap.mpr hπ, rfl⟩
  obtain ⟨P, hQP, hP⟩ : ∃ P : Subgroup G, Q ≤ P ∧
      CFSG.ABGLocalTools.IsSylowOf p P (H ⊓ M) := by
    have hQinf : Q ≤ H ⊓ M := le_inf h.Q_le_H h.Q_le_M
    have hQp : IsPGroup p (Q.subgroupOf (H ⊓ M)) :=
      (QSet.isPGroup_of_mem h.mem_Q).comap_subtype (K := H ⊓ M)
    obtain ⟨T, hQT⟩ := hQp.exists_le_sylow
    refine ⟨(T : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype, ?_, ⟨T, rfl⟩⟩
    intro q hq
    exact ⟨⟨q, hQinf hq⟩, hQT (Subgroup.mem_subgroupOf.mpr hq), rfl⟩
  obtain ⟨hPH, hN⟩ := h.isSylowOf_of_NineNineOne hp hU hP
  have hPM : P ≤ M := hP.le.trans inf_le_right
  have hEP : E ≤ P := h.stdE.2.1.trans hQP
  exact h.not_le (le_of_frattini (B := H) (U := R) (S := P) h hU le_rfl hRH hRnorm hOleR
    hUpR hPH hPM hEP hER)

end NineSetting

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
