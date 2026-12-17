module

public import CFSG.LocalAnalysis.ABGTheoremB.PropR2Input
public import CFSG.GroupTheory.ABGDGroups.LinearEmbedding
import CFSG.GroupTheory.ABGDGroups.LinearQuotient
import CFSG.LocalAnalysis.LyonsUnitaryFour.OrderThreeComplement
import CFSG.LocalAnalysis.ABGTheoremB.IV1
public import CFSG.LocalAnalysis.ABGTheoremB.Facts
import CFSG.GroupTheory.QuasiDihedralFusion.SemidihedralModel
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct
import CFSG.Shared.GroupTheory.PCore.Defs_2

public section

namespace CFSG.ABGTheoremB

open CFSG.QuasiDihedralFusion CFSG.ABGLocalTools
open CFSG.GorensteinWalter (PGammaL2 PSL2 pGammaL2PSLRange)

section Wreath

open CFSG.Open CFSG.Semidihedral
open CFSG.Wreathed (Wreath)

end Wreath

section Linear

variable {H : Type} [Group H] [Finite H]

theorem sup_normalizer_eq_top_of_linearDecomposition {F : Type} [Field F] [Finite F]
    {ι : H →* PGammaL2 F} {L E : Subgroup H} {S : Sylow 2 H}
    (hd : CFSG.ABGDGroups.IsLinearDecomposition ι L E S) (h3 : 3 < Nat.card F) (D : Subgroup H)
    {x : H} (hx : x ∈ (S : Subgroup H))
    (hxS : (S : Subgroup H) ≤ Subgroup.centralizer ({x} : Set H)) (p : ℕ) {PE : Subgroup H}
    (hPE : PE ≤ E) (N : Subgroup H) [hN : N.Normal] (hN1 : N ≠ ⊥) :
    N ⊔ Subgroup.normalizer ((pCoreIn p ((CFSG.ABGDGroups.linearCore ι ⊔ D) ⊓
      Subgroup.centralizer ({x} : Set H)) ⊔ PE : Subgroup H) : Set H) = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set L₀ := CFSG.ABGDGroups.linearCore ι with hL₀
  set K₀ : Subgroup H := (L₀ ⊔ D) ⊓ Subgroup.centralizer ({x} : Set H) with hK₀
  set Ubar : Subgroup H := pCoreIn p K₀ ⊔ PE with hUbar
  have hL₀n : L₀.Normal := hd.linearCore_normal
  have hL₀N : L₀ ≤ N := by
    obtain ⟨e⟩ := hd.nonempty_linearCore_mulEquiv
    have : IsSimpleGroup (PSL2 F) :=
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by omega)
    have hsimple : IsSimpleGroup L₀ := e.isSimpleGroup
    have hNL : (N.subgroupOf L₀).Normal := hN.subgroupOf L₀
    rcases hsimple.eq_bot_or_eq_top_of_normal (N.subgroupOf L₀) with hbot | htop
    · exfalso
      apply hN1
      have hinf : N ⊓ L₀ = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        have hy' : (⟨y, hy.2⟩ : L₀) ∈ N.subgroupOf L₀ := hy.1
        rw [hbot, Subgroup.mem_bot] at hy'
        exact (Subgroup.mem_bot).mpr (congrArg Subtype.val hy')
      have hcomm : ⁅N, L₀⁆ = ⊥ := le_bot_iff.mp (hinf ▸ Subgroup.commutator_le_inf N L₀)
      have hcent : N ≤ Subgroup.centralizer (L₀ : Set H) :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer).1 hcomm
      rw [eq_bot_iff]
      intro c hc
      have hιc : ι c ∈ Subgroup.centralizer (pGammaL2PSLRange F : Set (PGammaL2 F)) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [← hd.map_linearCore] at hy
        obtain ⟨l, hl, rfl⟩ := hy
        rw [← map_mul, ← map_mul, (Subgroup.mem_centralizer_iff.mp (hcent hc)) l hl]
      rw [CFSG.GorensteinWalter.pGammaL2_pslRange_centralizer_eq_bot F hd.isOddPrimePower_card h3,
        Subgroup.mem_bot] at hιc
      exact (Subgroup.mem_bot).mpr (hd.injective (hιc.trans (map_one ι).symm))
    · intro y hy
      have hy' : (⟨y, hy⟩ : L₀) ∈ N.subgroupOf L₀ := by
        rw [htop]
        exact Subgroup.mem_top _
      exact hy'
  have hL₀D : (L₀ ⊔ D).Normal :=
    cr23_normal_of_commutator_le (hd.commutator_le_linearCore.trans le_sup_left)
  have hEx : E ≤ Subgroup.centralizer ({x} : Set H) := by
    intro e he
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact ((Subgroup.mem_centralizer_iff.mp (hd.le_centralizer he)) x hx).symm
  have hK₀N : Subgroup.centralizer ({x} : Set H) ≤
      Subgroup.normalizer (pCoreIn p K₀ : Set H) := by
    intro g hg
    apply cr23_normalizer_le_normalizer_map (CFSG.pCore p K₀)
    apply Subgroup.inf_normalizer_le_normalizer_inf
    refine ⟨?_, Subgroup.le_normalizer hg⟩
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top g
  have hEcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
    intro a ha b hb
    have : IsCyclic E := hd.isCyclic
    exact congrArg Subtype.val ((IsCyclic.commGroup (α := E)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
  have hSPE : (S : Subgroup H) ≤ Subgroup.normalizer (PE : Set H) := by
    intro s hs
    apply mem_normalizer_of_mem_centralizer
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    exact ((Subgroup.mem_centralizer_iff.mp (hd.le_centralizer (hPE he))) s hs).symm
  have hEPE : E ≤ Subgroup.normalizer (PE : Set H) := by
    intro f hf
    apply mem_normalizer_of_mem_centralizer
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    exact hEcomm e (hPE he) f hf
  have hSN : (S : Subgroup H) ≤ Subgroup.normalizer (Ubar : Set H) :=
    (le_inf (hxS.trans hK₀N) hSPE).trans (normalizer_inf_normalizer_le_normalizer_sup _ _)
  have hEN : E ≤ Subgroup.normalizer (Ubar : Set H) :=
    (le_inf (hEx.trans hK₀N) hEPE).trans (normalizer_inf_normalizer_le_normalizer_sup _ _)
  have hSL : (S : Subgroup H) ≤ L := hd.sylow_le S
  have hL₀L : L₀ ≤ L := hd.linearCore_le
  have hLS : L ≤ L₀ ⊔ (S : Subgroup H) := by
    rcases hd.relIndex_linearCore with h1 | h2
    · exact (Subgroup.relIndex_eq_one.mp h1).trans le_sup_left
    · have hMle : L₀ ⊔ (S : Subgroup H) ≤ L := sup_le hL₀L hSL
      have hmul := Subgroup.relIndex_mul_relIndex L₀ (L₀ ⊔ (S : Subgroup H)) L le_sup_left hMle
      rw [h2] at hmul
      have hne : L₀.relIndex (L₀ ⊔ (S : Subgroup H)) ≠ 1 := by
        intro h1
        have hSL₀ : (S : Subgroup H) ≤ L₀ :=
          le_sup_right.trans (Subgroup.relIndex_eq_one.mp h1)
        have hidx := Subgroup.relIndex_mul_relIndex (S : Subgroup H) L₀ L hSL₀ hL₀L
        have hidx2 := Subgroup.relIndex_mul_index hSL
        apply S.not_dvd_index
        rw [← hidx2, ← hidx, h2]
        exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
      have h1 : (L₀ ⊔ (S : Subgroup H)).relIndex L = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ hmul) with h | h
        · exact absurd h hne
        · rw [h] at hmul
          omega
      exact Subgroup.relIndex_eq_one.mp h1
  apply top_le_iff.mp
  calc (⊤ : Subgroup H) = L ⊔ E := hd.sup_eq_top.symm
    _ ≤ L₀ ⊔ (S : Subgroup H) ⊔ E := sup_le_sup_right hLS _
    _ ≤ N ⊔ Subgroup.normalizer (Ubar : Set H) :=
        sup_le (sup_le (hL₀N.trans le_sup_left) (hSN.trans le_sup_right))
          (hEN.trans le_sup_right)

omit [Finite H] in
theorem sup_eq_top_of_mulEquiv_aSeven (e : H ≃* alternatingGroup (Fin 7)) (N : Subgroup H)
    [hN : N.Normal] (hN1 : N ≠ ⊥) (M : Subgroup H) : N ⊔ M = ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by norm_num)
  have hs : IsSimpleGroup H := e.isSimpleGroup
  rcases hs.eq_bot_or_eq_top_of_normal N with h | h
  · exact absurd h hN1
  · rw [h, top_sup_eq]

end Linear

section Ambient

variable {G : Type} [Group G] [Finite G]

namespace Setting

variable (σ : Setting G)

@[expose] def LinearImageForm (r : ℕ) (K U : Subgroup G) : Prop :=
  ∀ hxK : σ.x ∈ K, ∀ S : Sylow 2 (K ⧸ CFSG.oddCore K),
    (σ.D.subgroupOf K).map (QuotientGroup.mk' (CFSG.oddCore K)) ≤ S →
    ∀ (F : Type) [Field F] [Finite F] (ι : K ⧸ CFSG.oddCore K →* PGammaL2 F)
      (L E : Subgroup (K ⧸ CFSG.oddCore K)), CFSG.ABGDGroups.IsLinearDecomposition ι L E S →
      (U.subgroupOf K).map (QuotientGroup.mk' (CFSG.oddCore K)) = ⊥ ∨
        (3 < Nat.card F ∧ ∃ PE ≤ E,
          (U.subgroupOf K).map (QuotientGroup.mk' (CFSG.oddCore K)) =
            pCoreIn r ((CFSG.ABGDGroups.linearCore ι ⊔
                (σ.D.subgroupOf K).map (QuotientGroup.mk' (CFSG.oddCore K))) ⊓
              Subgroup.centralizer
                ({QuotientGroup.mk' (CFSG.oddCore K) ⟨σ.x, hxK⟩} : Set (K ⧸ CFSG.oddCore K))) ⊔
              PE)

theorem claimR23_of_imageForm (hσ : σ.IsValid) (hII : σ.ChapterIIFacts) (hh : σ.height = 1)
    {r : ℕ} {K U : Subgroup G} (hDK : σ.D ≤ K) (hKD : IsDGroup K) (hUK : U ≤ K)
    (hform : σ.LinearImageForm r K U) (L : Subgroup G) (hOL : oddCoreIn K < L) (hLK : L ≤ K)
    (hKL : K ≤ Subgroup.normalizer (L : Set G)) :
    K ≤ L ⊔ (K ⊓ Subgroup.normalizer ((oddCoreIn K ⊔ U : Subgroup G) : Set G)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set π := QuotientGroup.mk' (CFSG.oddCore K) with hπdef
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  set Ubar : Subgroup (K ⧸ CFSG.oddCore K) := (U.subgroupOf K).map π with hUbar
  have hxK : σ.x ∈ K := hDK (σ.T_le_D hσ σ.x_mem_T)
  obtain ⟨m, hSD⟩ : ∃ m, HasSemidihedralSylow G m := by
    rcases hσ.sylow with ⟨-, h⟩ | h
    · exact h
    · exact absurd h.1 (by rw [hh]; norm_num)
  have hW : ¬ ∃ n, HasWreathedSylow (K ⧸ CFSG.oddCore K) n := by
    rintro ⟨n, hn⟩
    rw [CFSG.ABGDGroups.hasWreathedSylow_quotient_oddCore_iff] at hn
    exact TotallyInverted.OmnibusDConjugacyQD.dq_not_hasWreathedSylow hSD K n hn
  have hDp : IsPGroup 2 σ.D := σ.S.isPGroup.to_le σ.D_le_S
  obtain ⟨SK, hSK⟩ := (hDp.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨S₁, hS₁⟩ := (SK.isPGroup.map K.subtype).exists_le_sylow
  have hDS₁ : σ.D ≤ (S₁ : Subgroup G) := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hDK]
    exact (Subgroup.map_mono hSK).trans hS₁
  have hxc := (hII.center_involution_of_sylow S₁ hDS₁).1
  set Sbar : Sylow 2 (K ⧸ CFSG.oddCore K) := SK.mapSurjective hπ with hSbar
  have hDS : (σ.D.subgroupOf K).map π ≤ (Sbar : Subgroup _) := by
    rw [hSbar, Sylow.coe_mapSurjective]
    exact Subgroup.map_mono hSK
  have hxD : (⟨σ.x, hxK⟩ : K) ∈ σ.D.subgroupOf K := σ.T_le_D hσ σ.x_mem_T
  have hxS : π ⟨σ.x, hxK⟩ ∈ (Sbar : Subgroup _) := hDS (Subgroup.mem_map_of_mem π hxD)
  have hSx : (Sbar : Subgroup (K ⧸ CFSG.oddCore K)) ≤
      Subgroup.centralizer ({π ⟨σ.x, hxK⟩} : Set (K ⧸ CFSG.oddCore K)) := by
    rw [hSbar, Sylow.coe_mapSurjective]
    rintro _ ⟨s, hs, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    have hsS₁ : (s : G) ∈ (S₁ : Subgroup G) := hS₁ ⟨s, hs, rfl⟩
    exact ((Subgroup.mem_centralizer_iff.mp hxc.2) (s : G) hsS₁)
  have hclaim : ∀ (N : Subgroup (K ⧸ CFSG.oddCore K)) [N.Normal], N ≠ ⊥ →
      N ⊔ Subgroup.normalizer (Ubar : Set (K ⧸ CFSG.oddCore K)) = ⊤ := by
    intro N hN hN1
    rcases CFSG.ABGDGroups.aSeven_or_linearDecomposition
        (CFSG.ABGDGroups.isDGroup_quotient_oddCore hKD)
        (ClassicalInvolution.QuaternionStructure.oddCore_quotient_oddCore_eq_bot K) hW with he7 | hlin
    · obtain ⟨e⟩ := he7
      exact sup_eq_top_of_mulEquiv_aSeven e N hN1 _
    · obtain ⟨F, _, _, ι, L', E, hd⟩ := hlin Sbar
      rcases hform hxK Sbar hDS F ι L' E hd with hU1 | ⟨h3, PE, hPE, hUeq⟩
      · rw [show Ubar = ⊥ from hU1, Subgroup.normalizer_eq_top, sup_top_eq]
      · rw [show Ubar = _ from hUeq]
        exact sup_normalizer_eq_top_of_linearDecomposition hd h3 _ hxS hSx r hPE N hN1
  set L' : Subgroup K := L.subgroupOf K with hL'
  have hL'n : L'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hLK).mpr hKL
  have hOL' : CFSG.oddCore K ≤ L' := by
    intro y hy
    exact hOL.le ⟨y, hy, rfl⟩
  have hN1 : L'.map π ≠ ⊥ := by
    intro hbot
    rw [Subgroup.map_eq_bot_iff, hπdef, QuotientGroup.ker_mk'] at hbot
    apply hOL.not_ge
    rw [← Subgroup.map_subgroupOf_eq_of_le hLK]
    exact Subgroup.map_mono hbot
  have hNn : (L'.map π).Normal := hL'n.map π hπ
  have htop := hclaim (L'.map π) hN1
  have hK' : (⊤ : Subgroup K) ≤ L' ⊔ Subgroup.normalizer
      ((CFSG.oddCore K ⊔ U.subgroupOf K : Subgroup K) : Set K) := by
    have h := congrArg (Subgroup.comap π) htop
    rw [← Subgroup.comap_sup_eq π _ _ hπ, Subgroup.comap_normalizer_eq_of_surjective _ hπ,
      hπdef, QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk', sup_eq_right.mpr hOL',
      Subgroup.comap_top] at h
    rw [h]
  have hmap := Subgroup.map_mono (f := K.subtype) hK'
  rw [Subgroup.map_sup, cr23_map_normalizer, Subgroup.map_sup,
    Subgroup.map_subgroupOf_eq_of_le hUK, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
    hL', Subgroup.map_subgroupOf_eq_of_le hLK] at hmap
  exact hmap

theorem claimR23_of_not_wreathed (hσ : σ.IsValid) (hII : σ.ChapterIIFacts) (hh : σ.height = 1)
    (h_c12 : ∀ J : Subgroup G, σ.IsV21Layer J → σ.HypIV7 σ.p → ∀ W ∈ σ.familyW J,
      ∀ P : Subgroup G, IsSylowOf σ.p P σ.C → σ.D ≤ Subgroup.normalizer (P : Set G) →
      ∀ K ∈ σ.familyMstar σ.p, W ≤ K →
      ∀ U ∈ maximals (signalizersPerm K σ.D W σ.p), U ∈ maximals (signalizers K σ.D σ.p) →
      P ≤ U → pPrimeCoreIn σ.p (U ⊔ W) = ⊥ → σ.LinearImageForm σ.p K U) :
    ∀ J : Subgroup G, σ.IsV21Layer J → σ.HypIV7 σ.p → ∀ W ∈ σ.familyW J,
      ∀ P : Subgroup G, IsSylowOf σ.p P σ.C → σ.D ≤ Subgroup.normalizer (P : Set G) →
      ∀ K ∈ σ.familyMstar σ.p, W ≤ K →
      ∀ U ∈ maximals (signalizersPerm K σ.D W σ.p), U ∈ maximals (signalizers K σ.D σ.p) →
      P ≤ U → pPrimeCoreIn σ.p (U ⊔ W) = ⊥ →
      ∀ L : Subgroup G, oddCoreIn K < L → L ≤ K → K ≤ Subgroup.normalizer (L : Set G) →
        K ≤ L ⊔ (K ⊓ Subgroup.normalizer ((oddCoreIn K ⊔ U : Subgroup G) : Set G)) := by
  intro J hJ hHyp W hW P hP hDP K hK hWK U hU1 hU2 hPU hUW L hOL hLK hKL
  exact σ.claimR23_of_imageForm hσ hII hh hK.2.1 hK.2.2.1.1 hU2.1.1
    (h_c12 J hJ hHyp W hW P hP hDP K hK hWK U hU1 hU2 hPU hUW) L hOL hLK hKL

theorem propR2Input_of_height_one (hσ : σ.IsValid) (hII : σ.ChapterIIFacts) (hh : σ.height = 1)
    (h91 : σ.PropIV91)
    (h_II61D : ∀ H : Subgroup G, σ.D ≤ H → IsDGroupWrt (σ.T.subgroupOf H) → ∀ r : ℕ, r.Prime →
      r ≠ 2 → CFSG.pCore r H ≠ ⊥ → CFSG.pPrimeCore r H ≤ CFSG.oddCore H → IsPStable r H)
    (h_c12 : ∀ J : Subgroup G, σ.IsV21Layer J → σ.HypIV7 σ.p → ∀ W ∈ σ.familyW J,
      ∀ P : Subgroup G, IsSylowOf σ.p P σ.C → σ.D ≤ Subgroup.normalizer (P : Set G) →
      ∀ K ∈ σ.familyMstar σ.p, W ≤ K →
      ∀ U ∈ maximals (signalizersPerm K σ.D W σ.p), U ∈ maximals (signalizers K σ.D σ.p) →
      P ≤ U → pPrimeCoreIn σ.p (U ⊔ W) = ⊥ → σ.LinearImageForm σ.p K U) :
    ∀ J : Subgroup G, σ.IsV21Layer J → V56.PropR2Input σ J :=
  σ.propR2Input_of hσ h91 h_II61D (σ.claimR23_of_not_wreathed hσ hII hh h_c12)

end Setting

end Ambient


end CFSG.ABGTheoremB
