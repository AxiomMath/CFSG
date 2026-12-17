module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineNineConseq
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineFive
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineTen
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.LocalHallConfinement
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.LocalAnalysis.RankThreeUC.AGL81CNineTen

public section

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.LocalAnalysis.RankThreeUC.S15 Subgroup

variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {p : ℕ} {Q H E : Subgroup G} {k : ℕ}

namespace NineSettingGen

variable {M : Subgroup G} {p : ℕ} {Q H E : Subgroup G} {k : ℕ}

theorem exists_sylow_nineSetting (h : NineSettingGen G M p Q H E 2) (hH2 : H ∈ H2Fam M Q)
    (hp : p ∉ sigmaM G M) (hU : NineNineOne M p) :
    ∃ P : Subgroup G, Q ≤ P ∧ NineSettingGen G M p P H E 2 ∧ H ∈ H2Fam M P ∧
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
  obtain ⟨hPH, hN⟩ :=
    _root_.CFSG.LocalAnalysis.RankThreeUC.AGL81C.isSylowOf_of_NineNineOne
      h.setting.maxLocal h.mem_Q h.Q_le_H hp hU hP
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

theorem pRank_le_of_mem_H2Fam (h : NineSettingGen G M p Q H E k) (hH2 : H ∈ H2Fam M Q)
    (hp : p ∉ sigmaM G M) :
    CFSG.Open.pRank p H ≤ 3 ∧
      (CFSG.Open.pRank p H = 3 → 4 ≤ evenRank G ∨ p ≤ 5) := by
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
  have h5 := h.nineFiveGen hp
  have hloc3 : rankThreeLocalRank p H ≤ 3 := h5.2.1.1
  refine ⟨(hle p h.prime.one_lt).trans hloc3, fun h3 => ?_⟩
  have h3' : rankThreeLocalRank p H = 3 := by
    have hge : 3 ≤ rankThreeLocalRank p H := h3 ▸ hle p h.prime.one_lt
    omega
  exact h5.2.1.2 h3'

theorem le_of_frattini (h : NineSettingGen G M p Q H E 2) (hU : NineNineOne M p)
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

theorem not_starImg_le_pCore (h : NineSettingGen G M p Q H E 2) (hp : p ∉ sigmaM G M)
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
  obtain ⟨hPH, hN⟩ :=
    _root_.CFSG.LocalAnalysis.RankThreeUC.AGL81C.isSylowOf_of_NineNineOne
      h.setting.maxLocal h.mem_Q h.Q_le_H hp hU hP
  have hPM : P ≤ M := hP.le.trans inf_le_right
  have hEP : E ≤ P := h.stdE.2.1.trans hQP
  exact h.not_le (h.le_of_frattini hU (B := H) (U := R) (S := P) le_rfl hRH hRnorm hOleR
    hUpR hPH hPM hEP hER)

end NineSettingGen

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
