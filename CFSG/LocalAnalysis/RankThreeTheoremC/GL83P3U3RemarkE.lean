module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkB
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkD
public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Quot
public import CFSG.LocalAnalysis.AGLEmbedding.NongenerationTransfer
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct
import CFSG.Shared.GroupTheory.ABGLocalTools.CoreLemmas
import CFSG.Shared.LocalAnalysis.RankThreeTheoremC.GL83Generic5Quot
import CFSG.Shared.LocalAnalysis.RankThreeTheoremC.Generic49U3.Config

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

section Generic

variable {p : ℕ}

private theorem PGroupData.map_of_injOn {H Y : Type*} [Group H] [Group Y]
    (hp : p.Prime) (φ : H →* Y)
    {P T D : Subgroup H} {x : H} (hinj : Set.InjOn φ (P : Set H)) (h : PGroupData p P T D x) :
    PGroupData p (P.map φ) (T.map φ) (D.map φ) (φ x) where
  T_le := Subgroup.map_mono h.T_le
  D_le := Subgroup.map_mono h.D_le
  sup_eq := by rw [← Subgroup.map_sup, h.sup_eq]
  inf_eq := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨t, ht, rfl⟩, ⟨d, hd, hdt⟩⟩
    have htd : d = t := hinj (h.D_le hd) (h.T_le ht) hdt
    have : t ∈ T ⊓ D := ⟨ht, htd ▸ hd⟩
    rw [h.inf_eq, Subgroup.mem_bot] at this
    simp [this]
  comm := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨d, hd, rfl⟩
    rw [← map_mul, ← map_mul, h.comm t ht d hd]
  T_card := by
    rw [RankThree.PartTwo.Sec13.card_map_eq_of_injOn φ (hinj.mono (SetLike.coe_subset_coe.mpr h.T_le))]
    exact h.T_card
  T_exp := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← map_pow, h.T_exp t ht, map_one]
  T_nonab := by
    intro hc
    apply h.T_nonab
    rw [isMulCommutative_iff_of_setLike]
    intro a ha b hb
    have hab : φ a * φ b = φ b * φ a :=
      isMulCommutative_iff_of_setLike.mp hc (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul] at hab
    exact hinj (P.mul_mem (h.T_le ha) (h.T_le hb)) (P.mul_mem (h.T_le hb) (h.T_le ha)) hab
  D_cyc := by
    have := h.D_cyc
    exact isCyclic_of_surjective (φ.subgroupMap D) (φ.subgroupMap_surjective D)
  x_mem := Subgroup.mem_map_of_mem φ h.x_mem
  x_ord := by
    have hxP : x ∈ P := h.D_le h.x_mem
    have hdvd : orderOf (φ x) ∣ p := h.x_ord ▸ orderOf_map_dvd φ x
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · exfalso
      have h1' : φ x = 1 := orderOf_eq_one_iff.mp h1
      have : x = 1 := hinj hxP P.one_mem (by rw [h1', map_one])
      have h2 : orderOf x = 1 := orderOf_eq_one_iff.mpr this
      rw [h.x_ord] at h2
      exact hp.ne_one h2
    · exact h1

private theorem PGroupData.subgroupOf {G : Type*} [Group G] {P T D : Subgroup G} {x : G}
    (M : Subgroup G) (hPM : P ≤ M) (hxM : x ∈ M) (h : PGroupData p P T D x) :
    PGroupData p (P.subgroupOf M) (T.subgroupOf M) (D.subgroupOf M) (⟨x, hxM⟩ : M) where
  T_le := fun a ha => h.T_le ha
  D_le := fun a ha => h.D_le ha
  sup_eq := by
    rw [← Subgroup.subgroupOf_sup (h.T_le.trans hPM) (h.D_le.trans hPM), h.sup_eq]
  inf_eq := by
    rw [eq_bot_iff]
    intro a ha
    have : (a : G) ∈ T ⊓ D := ⟨ha.1, ha.2⟩
    rw [h.inf_eq, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.mpr (Subtype.ext this)
  comm := fun t ht d hd => Subtype.ext (h.comm t ht d hd)
  T_card := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (h.T_le.trans hPM)).toEquiv]
    exact h.T_card
  T_exp := fun t ht => Subtype.ext (by simpa using h.T_exp t ht)
  T_nonab := by
    intro hc
    apply h.T_nonab
    rw [isMulCommutative_iff_of_setLike]
    intro a ha b hb
    have := isMulCommutative_iff_of_setLike.mp hc ⟨a, (h.T_le.trans hPM) ha⟩ ha
      ⟨b, (h.T_le.trans hPM) hb⟩ hb
    exact congrArg Subtype.val this
  D_cyc := by
    have := h.D_cyc
    exact (Subgroup.subgroupOfEquivOfLe (h.D_le.trans hPM)).symm.isCyclic.mp h.D_cyc
  x_mem := h.x_mem
  x_ord := by
    rw [Subgroup.orderOf_mk]
    exact h.x_ord

private theorem TorusProps.map_of_injOn {H Y : Type*} [Group H] [Group Y] (φ : H →* Y)
    {T F : Subgroup H}
    (hinj : Set.InjOn φ (T : Set H)) (h : TorusProps p T F) :
    TorusProps p (T.map φ) (F.map φ) where
  F_T := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨t, ht, rfl⟩
    exact ⟨f * t * f⁻¹, h.F_T f hf t ht, by simp⟩
  irred := by
    intro A hAT hzA hFA
    rw [zOf_map_of_injOn φ hinj] at hzA ⊢
    have hA : (A.comap φ ⊓ T).map φ = A := CFSG.AGLEmbedding.map_comap_inf_eq φ hAT
    have h1 := h.irred (A.comap φ ⊓ T) inf_le_right ?_ ?_
    · rcases h1 with h1 | h1
      · left; rw [← hA, h1]
      · right; rw [← hA, h1]
    · intro z hz
      exact ⟨hzA (Subgroup.mem_map_of_mem φ hz), hz.1⟩
    · intro f hf a ha
      refine ⟨?_, h.F_T f hf a ha.2⟩
      show φ (f * a * f⁻¹) ∈ A
      rw [map_mul, map_mul, map_inv]
      exact hFA (φ f) (Subgroup.mem_map_of_mem φ hf) (φ a) ha.1
  fpf := by
    rintro _ ⟨t₀, ht₀, rfl⟩ hf
    rw [zOf_map_of_injOn φ hinj] at hf ⊢
    refine Subgroup.mem_map_of_mem φ (h.fpf t₀ ht₀ fun f hf' => ?_)
    obtain ⟨z, hz, hzeq⟩ := hf (φ f) (Subgroup.mem_map_of_mem φ hf')
    have hmem : f * t₀ * f⁻¹ * t₀⁻¹ ∈ T :=
      T.mul_mem (h.F_T f hf' t₀ ht₀) (T.inv_mem ht₀)
    have : f * t₀ * f⁻¹ * t₀⁻¹ = z :=
      hinj hmem hz.1 (by rw [hzeq]; simp)
    rw [this]
    exact hz
  onto := by
    intro z hz k hk
    rw [zOf_map_of_injOn φ hinj] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨f, hf, hfz⟩ := h.onto z₀ hz₀ k hk
    refine ⟨φ f, Subgroup.mem_map_of_mem φ hf, ?_⟩
    have := congrArg φ hfz
    simpa [map_mul, map_inv, map_pow] using this

private theorem TorusProps.subgroupOf {G : Type*} [Group G] {T F : Subgroup G} (M : Subgroup G)
    (hTM : T ≤ M) (hFM : F ≤ M) (h : TorusProps p T F) :
    TorusProps p (T.subgroupOf M) (F.subgroupOf M) where
  F_T := fun f hf t ht => h.F_T f hf t ht
  irred := by
    intro A hAT hzA hFA
    rw [zOf_subgroupOf M hTM] at hzA ⊢
    have hmapT : (T.subgroupOf M).map M.subtype = T := Subgroup.map_subgroupOf_eq_of_le hTM
    have hmapZ : ((zOf T).subgroupOf M).map M.subtype = zOf T :=
      Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans hTM)
    have h1 := h.irred (A.map M.subtype) ?_ ?_ ?_
    · rcases h1 with h1 | h1
      · left; apply Subgroup.map_injective M.subtype_injective; rw [h1, hmapZ]
      · right; apply Subgroup.map_injective M.subtype_injective; rw [h1, hmapT]
    · rw [← hmapT]; exact Subgroup.map_mono hAT
    · rw [← hmapZ]; exact Subgroup.map_mono hzA
    · rintro f hf _ ⟨a, ha, rfl⟩
      exact ⟨⟨f, hFM hf⟩ * a * ⟨f, hFM hf⟩⁻¹, hFA ⟨f, hFM hf⟩ hf a ha, rfl⟩
  fpf := by
    intro t ht hf
    rw [zOf_subgroupOf M hTM] at hf ⊢
    exact h.fpf t ht fun f hf' => hf ⟨f, hFM hf'⟩ hf'
  onto := by
    intro z hz k hk
    rw [zOf_subgroupOf M hTM] at hz
    obtain ⟨f, hf, hfz⟩ := h.onto z hz k hk
    exact ⟨⟨f, hFM hf⟩, hf, Subtype.ext hfz⟩

private theorem isSylowOf_top_subgroupOf {G : Type*} [Group G] [Finite G] [Fact p.Prime]
    (P : Sylow p G)
    {M : Subgroup G} (hPM : (P : Subgroup G) ≤ M) :
    CFSG.ABGLocalTools.IsSylowOf p ((P : Subgroup G).subgroupOf M) (⊤ : Subgroup M) := by
  obtain ⟨T, hT⟩ := sylow_subgroupOf P hPM
  rw [CFSG.ABGLocalTools.isSylowOf_iff, Subgroup.relIndex_top_right, ← hT]
  exact ⟨le_top, T.isPGroup, T.not_dvd_index⟩

end Generic

theorem case2Data3_of_G {p : ℕ} [Fact p.Prime] (hp3 : p = 3) {G : Type} [Group G] [Finite G]
    (hK : CFSG.Open.IsKProper G) {P : Sylow p G} {M : Subgroup G} (hMtop : M ≠ ⊤)
    (hPM : (P : Subgroup G) ≤ M) (hrank : CFSG.Open.pRank p M ≤ 3)
    {x : G} (hxM : x ∈ M) {T D F N : Subgroup G}
    (hpd : PGroupData p (P : Subgroup G) T D x) (hF : TorusProps p T F) (hFM : F ≤ M)
    (hFD : ∀ f ∈ F, ∀ d ∈ D, f * d * f⁻¹ = d)
    (hser : CentSeries p (M ⊓ Subgroup.centralizer ({x} : Set G)) (P : Subgroup G) N)
    (hwc : U3LineWC x (P : Subgroup G)) :
    Case2Data3 p
      (((P : Subgroup G).subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)))
      ((T.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)))
      ((D.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)))
      ((F.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)))
      (QuotientGroup.mk' (primeComplementCore (G := ↥M) p) ⟨x, hxM⟩) := by
  have hp : p.Prime := Fact.out
  have hTP : T ≤ (P : Subgroup G) := hpd.T_le
  have hTM : T ≤ M := hTP.trans hPM
  have hPp : IsPGroup p ((P : Subgroup G).subgroupOf M) := P.isPGroup.comap_subtype
  have hinj : Set.InjOn (QuotientGroup.mk' (primeComplementCore (G := ↥M) p))
      (((P : Subgroup G).subgroupOf M : Subgroup ↥M) : Set ↥M) :=
    Generic41Spor.szh2_injOn_mk hp _ (primeComplementCore_coprime p) hPp
  have hpd' := PGroupData.subgroupOf M hPM hxM hpd
  have hF' := TorusProps.subgroupOf M hTM hFM hF
  have hTinj : Set.InjOn (QuotientGroup.mk' (primeComplementCore (G := ↥M) p))
      ((T.subgroupOf M : Subgroup ↥M) : Set ↥M) := hinj.mono (fun a ha => hTP ha)
  have hx : orderOf x = p := hpd.x_ord
  have hao : orderOf (⟨x, hxM⟩ : ↥M) = p := by rw [Subgroup.orderOf_mk]; exact hx
  refine
    { prime := hp
      three := hp3
      core := primeComplementCore_quotient_eq_bot p
      catalog := (CFSG.AGLEmbedding.catalogSimpleSections_of_isKProper hK M hMtop).quotient _
      rank := rank_quot hp M hrank
      sylow := ?_
      pdata := PGroupData.map_of_injOn hp _ hinj hpd'
      torus := TorusProps.map_of_injOn _ hTinj hF'
      F_D := ?_
      series := centSeries_quot hp hxM hx hser
      wc := ?_ }
  · obtain ⟨T', hT'⟩ := sylow_subgroupOf P hPM
    exact ⟨T'.mapSurjective (QuotientGroup.mk'_surjective _), by rw [Sylow.coe_mapSurjective, hT']⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨d, hd, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (hFD f hf d hd))
  · intro g hg
    have ha : IsPGroup p (Subgroup.zpowers (⟨x, hxM⟩ : ↥M)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hao, pow_one])
    exact weaklyClosed_map_mk_of_sylow _ (isSylowOf_top_subgroupOf P hPM) ha
      (fun g' hg' => wc_subgroupOf hxM hwc g' hg') g hg

theorem u3_normal_core_proof_gen3 {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G}
    {M : Subgroup G} {x : G} {J : Subgroup G} (hS : Setting G) (hD1 : TheoremD1 G)
    (hU0 : FullCoreLocal G) (hInn : KFactInnerAction) (hWC : KFactWeakClosure)
    (hHeis3 : KFactWeakClosureHeisThree)
    {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig3 Typ G p P M x J)
    (hfus : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) ∧ U3LineWC x (P : Subgroup G))
    (hTstr : TypeTStruct p P x J) (hSdec : TypeSDecomp p P x J) (hAut : TypeAutPCard Typ p)
    (hIrr : TypeTorusIrred Typ p) (hFpf : TypeTorusFpf Typ p) (hOn : TypeTorusOnCenter Typ p)
    (hmax : TypeBorelMax Typ p) :
    M ≤ Subgroup.normalizer ((u3T P x J ⊔ rankThreePrimeCore p M : Subgroup G) : Set G) := by
  have : Fact p.Prime := ⟨hc.prime⟩
  obtain ⟨hPC, hwc⟩ := hfus
  have hpd := u3_pdata_gen3 hc hPC hTstr hSdec hAut
  obtain ⟨F, hFM, hF, hFD⟩ := u3_exists_Fhat_gen3 hS hc hPC hpd hpd.sup_eq.ge
    (u3_torusProps_NJ_gen3 hc hIrr hFpf hOn)
  obtain ⟨N, hser⟩ := u3_centSeries_gen3 hS hD1 hU0 hc hPC hTstr hmax hpd
  have hMtop : M ≠ ⊤ := fun h => hc.not_le (h ▸ le_top)
  have hPM : (P : Subgroup G) ≤ M := (sylow_le_of_isCoreMaxLocal hS hc.sigma hc.core).1
  have hrank : CFSG.Open.pRank p M ≤ 3 := by
    have h1 := local_pRank_le_evenRank p (sigmaA_prime p hc.sigma) (sigmaA_odd p hc.sigma) M
      hc.core.1.1
    rw [hS.rank] at h1
    exact h1
  have hxM : x ∈ M := hPM (hpd.D_le hpd.x_mem)
  have hdata := case2Data3_of_G hc.three hS.kProper hMtop hPM hrank hxM hpd hF hFM hFD hser hwc
  have hnorm := case2_core3 hdata hInn hWC hHeis3
  exact normalizes_of_quotient_normal (hpd.T_le.trans hPM) hnorm

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
