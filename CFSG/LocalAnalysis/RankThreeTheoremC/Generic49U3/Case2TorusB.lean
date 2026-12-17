module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Cyclic
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Basic
public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2K0
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor (PointConfig pointConfig_of_u3)

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x : G}
  {J : Subgroup G}

private theorem mem_normalizer_T {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig Typ G p P M x J) {m : G}
    (hmP : m ∈ Subgroup.normalizer ((P : Subgroup G) : Set G))
    (hmC : m ∈ Subgroup.centralizer ({x} : Set G)) :
    m ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) := by
  have h1 : m ∈ Subgroup.normalizer (((P : Subgroup G) ⊓ Subgroup.centralizer ({x} : Set G) :
      Subgroup G) : Set G) :=
    Subgroup.inf_normalizer_le_normalizer_inf ⟨hmP, Subgroup.le_normalizer hmC⟩
  exact Subgroup.inf_normalizer_le_normalizer_inf ⟨h1, hc.cent_le hmC⟩

private theorem K0_centralizes_T {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig Typ G p P M x J) {k : G} (hk : k ∈ u3K0 p x J)
    (hkN : k ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G)) :
    ∀ t ∈ u3T P x J, k * t * k⁻¹ = t := by
  intro t ht
  have h1 : k * t * k⁻¹ * t⁻¹ ∈ u3T P x J :=
    (u3T P x J).mul_mem ((Subgroup.mem_normalizer_iff.mp hkN t).mp ht) ((u3T P x J).inv_mem ht)
  have h2 : k * t * k⁻¹ * t⁻¹ ∈ u3K0 p x J := by
    have := (u3K0 p x J).mul_mem hk
      (u3K0_conj_gen hc t (GL83P3U3RemarkAux.u3T_le_C ht) k⁻¹ ((u3K0 p x J).inv_mem hk))
    simpa [mul_assoc] using this
  have h3 : k * t * k⁻¹ * t⁻¹ ∈ u3T P x J ⊓ u3K0 p x J := ⟨h1, h2⟩
  rw [u3_T_inf_K0_gen hc, Subgroup.mem_bot] at h3
  exact mul_inv_eq_one.mp h3

theorem u3_frattini_NC_gen {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig Typ G p P M x J)
    (_hP : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G)) (hPdec : (P : Subgroup G) ≤ u3T P x J ⊔ ((P : Subgroup G) ⊓ u3K0 p x J)) :
    ∀ n ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) ⊓ J,
      ∃ e ∈ u3T P x J ⊔ u3K0 p x J, ∃ m ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) ⊓
        Subgroup.centralizer ({x} : Set G), n = e * m := by
  intro n hn
  have : Fact p.Prime := ⟨hc.prime⟩
  obtain ⟨hnT, hnJ⟩ := Subgroup.mem_inf.mp hn
  have hnC : n ∈ Subgroup.centralizer ({x} : Set G) := hc.le_cent hnJ
  have hnK : n ∈ Subgroup.normalizer ((u3K0 p x J : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · intro hk
      exact u3K0_conj_gen hc n hnC k hk
    · intro hk
      have := u3K0_conj_gen hc n⁻¹ (Subgroup.inv_mem _ hnC) _ hk
      simpa [mul_assoc] using this
  have hnE : n ∈ Subgroup.normalizer ((u3T P x J ⊔ u3K0 p x J : Subgroup G) : Set G) :=
    Subgroup.inf_normalizer_le_normalizer_sup _ _ ⟨hnT, hnK⟩
  have hPE : (P : Subgroup G) ≤ u3T P x J ⊔ u3K0 p x J :=
    hPdec.trans (sup_le_sup_left inf_le_right _)
  have hsyl : CFSG.ABGLocalTools.IsSylowOf p (P : Subgroup G) (u3T P x J ⊔ u3K0 p x J) :=
    ⟨P.subtype hPE, by rw [Sylow.coe_subtype, Subgroup.map_subgroupOf_eq_of_le hPE]⟩
  obtain ⟨e, he, m, hm, rfl⟩ := GL83P3U3RemarkAux.frattini_split hsyl hnE
  have heC : e ∈ Subgroup.centralizer ({x} : Set G) := by
    have hle : u3T P x J ⊔ u3K0 p x J ≤ Subgroup.centralizer ({x} : Set G) :=
      sup_le GL83P3U3RemarkAux.u3T_le_C GL83P3U3RemarkAux.u3K0_le_C
    exact hle he
  have hmC : m ∈ Subgroup.centralizer ({x} : Set G) := by
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ heC) hnC
    simpa using this
  exact ⟨e, he, m, Subgroup.mem_inf.mpr ⟨hm, hmC⟩, rfl⟩

private theorem NJ_action {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig Typ G p P M x J)
    (hP : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G))
    (hpd : PGroupData p (P : Subgroup G) (u3T P x J) ((P : Subgroup G) ⊓ u3K0 p x J) x)
    (hPdec : (P : Subgroup G) ≤ u3T P x J ⊔ ((P : Subgroup G) ⊓ u3K0 p x J)) {F : Subgroup G}
    (hFdec : ∀ m ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) ⊓
      Subgroup.centralizer ({x} : Set G), ∃ s ∈ (P : Subgroup G), ∃ f ∈ F, m = s * f)
    (hFT : ∀ f ∈ F, ∀ t ∈ u3T P x J, f * t * f⁻¹ ∈ u3T P x J) :
    ∀ n ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) ⊓ J,
      ∃ τ ∈ u3T P x J, ∃ f ∈ F, ∀ t ∈ u3T P x J, n * t * n⁻¹ = τ * (f * t * f⁻¹) * τ⁻¹ := by
  intro n hn
  have pd := hpd
  have hnN : n ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) := (Subgroup.mem_inf.mp hn).1
  obtain ⟨e, he, m, hm, hnem⟩ := u3_frattini_NC_gen hc hP hPdec n hn
  obtain ⟨hmP, hmC⟩ := Subgroup.mem_inf.mp hm
  have hmN : m ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) :=
    mem_normalizer_T hc hmP hmC
  have heN : e ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) := by
    have h1 : e = n * m⁻¹ := by rw [hnem]; group
    rw [h1]
    exact Subgroup.mul_mem _ hnN (Subgroup.inv_mem _ hmN)
  obtain ⟨s, hsP, f, hfF, hmsf⟩ := hFdec m hm
  have he' : e ∈ u3K0 p x J ⊔ u3T P x J := by rwa [sup_comm] at he
  obtain ⟨k, hk, t₁, ht₁, hekt⟩ := mem_sup_of_normalizes
    (fun b hb a ha => u3K0_conj_gen hc b (GL83P3U3RemarkAux.u3T_le_C hb) a ha) he'
  have hkN : k ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) := by
    have h1 : k = e * t₁⁻¹ := by rw [hekt]; group
    rw [h1]
    exact Subgroup.mul_mem _ heN (Subgroup.inv_mem _ (Subgroup.le_normalizer ht₁))
  have hkc := K0_centralizes_T hc hk hkN
  have hsTD : s ∈ u3T P x J ⊔ ((P : Subgroup G) ⊓ u3K0 p x J) := by rw [pd.sup_eq]; exact hsP
  obtain ⟨t₀, ht₀, d₀, hd₀, hstd⟩ := mem_sup_of_normalizes
    (fun b hb a ha => by rw [← pd.comm a ha b hb]; simpa using ha) hsTD
  refine ⟨t₁ * t₀, (u3T P x J).mul_mem ht₁ ht₀, f, hfF, fun t ht => ?_⟩
  have hy : f * t * f⁻¹ ∈ u3T P x J := hFT f hfF t ht
  have hd : d₀ * (f * t * f⁻¹) * d₀⁻¹ = f * t * f⁻¹ := by
    rw [← pd.comm _ hy d₀ hd₀]
    group
  have hz : (t₁ * t₀) * (f * t * f⁻¹) * (t₁ * t₀)⁻¹ ∈ u3T P x J :=
    (u3T P x J).mul_mem ((u3T P x J).mul_mem ((u3T P x J).mul_mem ht₁ ht₀) hy)
      ((u3T P x J).inv_mem ((u3T P x J).mul_mem ht₁ ht₀))
  rw [hnem, hmsf, hekt, hstd]
  calc k * t₁ * (t₀ * d₀ * f) * t * (k * t₁ * (t₀ * d₀ * f))⁻¹
      = k * ((t₁ * t₀) * (d₀ * (f * t * f⁻¹) * d₀⁻¹) * (t₁ * t₀)⁻¹) * k⁻¹ := by group
    _ = k * ((t₁ * t₀) * (f * t * f⁻¹) * (t₁ * t₀)⁻¹) * k⁻¹ := by rw [hd]
    _ = (t₁ * t₀) * (f * t * f⁻¹) * (t₁ * t₀)⁻¹ := hkc _ hz

theorem u3_exists_Fhat_gen {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hS : Setting G) (hc : PointConfig Typ G p P M x J)
    (hP : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G)) (hpd : PGroupData p (P : Subgroup G) (u3T P x J) ((P : Subgroup G) ⊓ u3K0 p x J) x) (hPdec : (P : Subgroup G) ≤ u3T P x J ⊔ ((P : Subgroup G) ⊓ u3K0 p x J)) (hNJ : TorusProps p (u3T P x J) (Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) ⊓ J)) :
    ∃ F : Subgroup G, F ≤ M ∧ TorusProps p (u3T P x J) F ∧
      ∀ f ∈ F, ∀ d ∈ (P : Subgroup G) ⊓ u3K0 p x J, f * d * f⁻¹ = d := by
  have : Fact p.Prime := ⟨hc.prime⟩
  have pd := hpd
  obtain ⟨F, hFN, hFdec, s, hs, hFs⟩ := exists_pcomplement P
    (Subgroup.normalizer ((P : Subgroup G) : Set G) ⊓ Subgroup.centralizer ({x} : Set G))
    (le_inf Subgroup.le_normalizer hP) inf_le_left
  have hNM := CFSG.LocalAnalysis.RankThreeTheoremC.normalizer_sylow_le hS hc.sigma hc.core
  have hFT : ∀ f ∈ F, ∀ t ∈ u3T P x J, f * t * f⁻¹ ∈ u3T P x J := fun f hf t ht => by
    obtain ⟨hfP, hfC⟩ := Subgroup.mem_inf.mp (hFN hf)
    exact (Subgroup.mem_normalizer_iff.mp (mem_normalizer_T hc hfP hfC) t).mp ht
  have hTcomm := GL83P3U3RemarkAux.comm_mem_zOf pd.T_card pd.T_nonab
  have hact := NJ_action hc hP hpd hPdec hFdec hFT
  refine ⟨F, fun f hf => hNM (Subgroup.mem_inf.mp (hFN hf)).1, ⟨hFT, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro A hAT hZA hAF
    refine hNJ.irred A hAT hZA ?_
    intro n hn a ha
    obtain ⟨τ, hτ, f, hf, hnt⟩ := hact n hn
    rw [hnt a (hAT ha)]
    have h1 : f * a * f⁻¹ ∈ A := hAF f hf a ha
    have h2 := hTcomm τ hτ _ (hAT h1)
    have h3 : τ * (f * a * f⁻¹) * τ⁻¹ =
        (τ * (f * a * f⁻¹) * τ⁻¹ * (f * a * f⁻¹)⁻¹) * (f * a * f⁻¹) := by group
    rw [h3]
    exact A.mul_mem (hZA h2) h1
  ·
    intro t ht hFt
    refine hNJ.fpf t ht ?_
    intro n hn
    obtain ⟨τ, hτ, f, hf, hnt⟩ := hact n hn
    rw [hnt t ht]
    have h2 := hTcomm τ hτ _ (hFT f hf t ht)
    have h3 := hFt f hf
    have h4 : τ * (f * t * f⁻¹) * τ⁻¹ * t⁻¹ =
        (τ * (f * t * f⁻¹) * τ⁻¹ * (f * t * f⁻¹)⁻¹) * (f * t * f⁻¹ * t⁻¹) := by group
    rw [h4]
    exact (zOf (u3T P x J)).mul_mem h2 h3
  ·
    intro z hz k hk
    obtain ⟨n, hn, hnz⟩ := hNJ.onto z hz k hk
    obtain ⟨τ, hτ, f, hf, hnt⟩ := hact n hn
    refine ⟨f, hf, ?_⟩
    have hfN : f ∈ Subgroup.normalizer ((u3T P x J : Subgroup G) : Set G) := by
      obtain ⟨hfP, hfC⟩ := Subgroup.mem_inf.mp (hFN hf)
      exact mem_normalizer_T hc hfP hfC
    have hfz := GL83P3U3RemarkAux.zOf_conj_mem hfN hz
    rw [← hnz, hnt z hz.1]
    have h5 := Subgroup.mem_centralizer_iff.mp hfz.2 τ hτ
    rw [h5]
    group
  ·
    intro f hf d hd
    have : IsCyclic ↥((P : Subgroup G) ⊓ u3K0 p x J) := pd.D_cyc
    obtain ⟨hfP, hfC⟩ := Subgroup.mem_inf.mp (hFN hf)
    refine cyclic_coprime_aut_trivial hc.prime ?_ pd.x_mem pd.x_ord ?_ ?_ hs ?_ d hd
    · intro d' hd'
      obtain ⟨j, hj⟩ := P.isPGroup ⟨d', hd'.1⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    · intro d' hd'
      exact ⟨(Subgroup.mem_normalizer_iff.mp hfP d').mp hd'.1, u3K0_conj_gen hc f hfC d' hd'.2⟩
    · have h6 := Subgroup.mem_centralizer_iff.mp hfC x (Set.mem_singleton x)
      rw [← h6]
      group
    · intro d' hd'
      rw [hFs f hf]
      simp

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
