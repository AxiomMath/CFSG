module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs
public import CFSG.LocalAnalysis.StandardType.GGPresentation
public import CFSG.LieType.Universal.Catalog
public import Certificates.Certificate46
public import Certificates.Certificate47
public import Certificates.Certificate48
public import Certificates.Certificate50
public import Certificates.Certificate51
public import Certificates.Certificate52
public import Certificates.Certificate54
public import Certificates.Certificate55
public import Certificates.Certificate56
public import Certificates.Certificate57
public import Certificates.Certificate58
public import Certificates.Certificate60
public import Certificates.Certificate61
public import Certificates.Certificate62
public import Certificates.Certificate63
public import Certificates.Certificate64
public import Certificates.Certificate65
public import Certificates.Certificate66
public import Certificates.Certificate67
public import Certificates.Certificate69
public import Certificates.Certificate70
public import Certificates.Certificate71
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate115
public import Certificates.Certificate116
public import Certificates.Certificate123

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Assembly.LowTwoRank

section Abstract

variable {U : Type*} [Group U] (Δ : UniversalRootDatum U)

@[expose] def ggTorus : Subgroup U :=
  ⨅ γ ∈ Δ.roots, Subgroup.normalizer (Δ.rootGroup γ : Set U)

variable {G : Type*} [Group G]

@[expose] def GGPsiInnerDiag (ψ : U →* G) (c : G) : Prop :=
  ∃ g ∈ ψ.range, ∀ γ ∈ Δ.roots, ∃ h ∈ ggTorus Δ, ∀ z ∈ Δ.rootGroup γ,
    (c * g)⁻¹ * ψ z * (c * g) = ψ (h * z * h⁻¹)

@[expose] def GGLongRoot (γ : Fin Δ.rank → ℤ) : Prop :=
  ∃ (w : GGWeyl Δ) (γ₀ : Fin Δ.rank → ℤ), γ₀ ∈ Δ.roots ∧
    (∀ δ ∈ Δ.roots, ∑ i, δ i ≤ ∑ i, γ₀ i) ∧ γ = weylAction Δ.isFiniteType w γ₀

@[expose] def GGTwistedTag (t : StatedLieTag) : Prop :=
  t = .PSU ∨ t = .POmegaMinus ∨ t = .twistedE6

@[expose] def GGRootClass (t : StatedLieTag) (γ : Fin Δ.rank → ℤ) : Prop :=
  γ ∈ Δ.roots ∧ (GGTwistedTag t → GGLongRoot Δ γ)

@[expose] def ggRootSub (ψ : U →* G) (γ : Fin Δ.rank → ℤ) (u : U) : Subgroup G :=
  ((Δ.rootGroup γ).map (MulAut.conj u).toMonoidHom).map ψ

@[expose] def GGRootInvolution (t : StatedLieTag) (ψ : U →* G) (r : G) : Prop :=
  orderOf r = 2 ∧ ∃ γ, GGRootClass Δ t γ ∧ ∃ u : U, r ∈ ggRootSub Δ ψ γ u

end Abstract

section Core

variable {G : Type} [Group G] [Finite G] {U : Type} [Group U]

@[expose] def GGSixHypV2Core (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G)
    (Δ : UniversalRootDatum U) (t : StatedLieTag) (n f : ℕ) (ψ : U →* G) : Prop :=
  GGBstar p B Bs ∧ LargeEvenStdSub p B x L D J ∧
    (StatedLieAdmissible t n 2 f ∧ 2 ≤ Δ.rank) ∧
    (ψ.range = ggG0 p B x L D J ∧ ψ.ker ≤ Subgroup.center U) ∧
    (commutator ↥(ggG0 p B x L D J) = ⊤ ∧
      LieModel (↥(ggG0 p B x L D J) ⧸ Subgroup.center ↥(ggG0 p B x L D J)) t n 2 f) ∧
    (Bs ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G) ∧ ∀ b ∈ Bs, GGPsiInnerDiag Δ ψ b) ∧
    Subgroup.normalizer (B : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G) ∧
    Subgroup.normalizer (Bs : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G)

end Core

section Genuine

noncomputable abbrev ggU (t : StatedLieTag) (n f : ℕ) : LieUniversal :=
  lieUniversal t n 2 f Nat.prime_two

variable {G : Type} [Group G] [Finite G]

@[expose] def GGSixHypV2 (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G) : Prop :=
  ∃ (t : StatedLieTag) (n f : ℕ) (ψ : (ggU t n f).K →* G),
    GGSixHypV2Core p B Bs x L D J (ggU t n f).D t n f ψ

end Genuine

end CFSG.StandardType

end

namespace CFSG.StandardType.LieKnownR2.Short
open CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.TwistedE6
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Minuscule
open scoped commutatorElement

public theorem mem_normalizer_ggSub_of_forall
    {k : Type} [Field k] (θ : k →+* k)
    (S : Set (Fin (Tag.rank .F4) → ℤ)) {u : fixedGroup k θ}
    (h : ∀ γ ∈ S, ∀ x ∈ twistedRootGroup k θ γ, u * x * u⁻¹ ∈ ggSub (twistedDatum k θ) S)
    (h' : ∀ γ ∈ S, ∀ x ∈ twistedRootGroup k θ γ, u⁻¹ * x * u ∈ ggSub (twistedDatum k θ) S) :
    u ∈ Subgroup.normalizer
      ((ggSub (twistedDatum k θ) S : Subgroup (fixedGroup k θ)) : Set (fixedGroup k θ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hm : (ggSub (twistedDatum k θ) S).map (MulAut.conj u).toMonoidHom ≤
        ggSub (twistedDatum k θ) S := by
      change (⨆ γ ∈ S, (twistedDatum k θ).rootGroup γ).map
        (MulAut.conj u).toMonoidHom ≤ ⨆ γ ∈ S, (twistedDatum k θ).rootGroup γ
      rw [Subgroup.map_iSup]
      refine iSup_le fun γ => ?_
      rw [Subgroup.map_iSup]
      refine iSup_le fun hγ => ?_
      rintro y ⟨z, hz, rfl⟩
      change u * z * u⁻¹ ∈ ggSub (twistedDatum k θ) S
      exact h γ hγ z hz
    exact hm ⟨x, hx, rfl⟩
  · intro hx
    have hm : (ggSub (twistedDatum k θ) S).map (MulAut.conj u⁻¹).toMonoidHom ≤
        ggSub (twistedDatum k θ) S := by
      change (⨆ γ ∈ S, (twistedDatum k θ).rootGroup γ).map
        (MulAut.conj u⁻¹).toMonoidHom ≤ ⨆ γ ∈ S, (twistedDatum k θ).rootGroup γ
      rw [Subgroup.map_iSup]
      refine iSup_le fun γ => ?_
      rw [Subgroup.map_iSup]
      refine iSup_le fun hγ => ?_
      rintro y ⟨z, hz, rfl⟩
      change u⁻¹ * z * u ∈ ggSub (twistedDatum k θ) S
      exact h' γ hγ z hz
    have hmem := hm ⟨u * x * u⁻¹, hx, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hmem

end CFSG.StandardType.LieKnownR2.Short

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.Assembly.LowTwoRank

public theorem fsp_det_E8
    (f : ℕ) : (ggU .E8 6 f).D.cartan.det = 1 := by
  change (Tag.cartan .E8).det = 1
  exact CFSG.LieType.Chevalley.det_cartan_E8

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.Assembly.LowTwoRank

public theorem fsp_det_E7
    (f : ℕ) : (ggU .E7 6 f).D.cartan.det = 2 := by
  change (Tag.cartan .E7).det = 2
  exact CFSG.LieType.Chevalley.det_cartan_E7

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.Assembly.LowTwoRank

public theorem fsp_det_F4
    (f : ℕ) : (ggU .F4 6 f).D.cartan.det = 1 := by
  change (Tag.cartan .F4).det = 1
  exact CFSG.LieType.Chevalley.det_cartan_F4

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.Assembly.LowTwoRank

public theorem fsp_det_E6
    (f : ℕ) : (ggU .E6 6 f).D.cartan.det = 3 := by
  change (Tag.cartan .E6).det = 3
  exact CFSG.LieType.Chevalley.det_cartan_E6

end CFSG.StandardType

namespace CFSG.StandardType.LieKnownR2.Short
open CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped commutatorElement

public theorem ggLongRoot_weylAction_iff {U : Type} [Group U] (Δ : UniversalRootDatum U) (w : GGWeyl Δ)
    (γ : Fin Δ.rank → ℤ) :
    GGLongRoot Δ (weylAction Δ.isFiniteType w γ) ↔ GGLongRoot Δ γ := by
  constructor
  · rintro ⟨w', γ₀, hγ₀, hmax, hγw⟩
    refine ⟨w⁻¹ * w', γ₀, hγ₀, hmax, ?_⟩
    rw [weylAction_mul_apply, ← hγw, weylAction_inv_apply_apply]
  · rintro ⟨w', γ₀, hγ₀, hmax, hγw⟩
    exact ⟨w * w', γ₀, hγ₀, hmax, by rw [weylAction_mul_apply, hγw]⟩

end CFSG.StandardType.LieKnownR2.Short

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.LieType.Steinberg

public theorem conj_mem_ggTorus_of_actsAs {K : Type*} [Group K] {D : UniversalRootDatum K}
    {h m : K} {w : (coxeterMatrix D.isFiniteType).Group} (hh : h ∈ ggTorus D)
    (hm : ActsAs D m w) : m * h * m⁻¹ ∈ ggTorus D := by
  refine Subgroup.mem_iInf.mpr fun δ => Subgroup.mem_iInf.mpr fun hδ => ?_
  have hδ' : weylAction D.isFiniteType w⁻¹ δ ∈ D.roots := weylAction_mem_roots _ _ hδ
  have hN : h ∈ Subgroup.normalizer (D.rootGroup (weylAction D.isFiniteType w⁻¹ δ) : Set K) :=
    Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hh _) hδ'
  rw [mem_normalizer_iff_map_conj, mul_assoc, map_conj_mul, map_conj_mul, hm.inv δ hδ,
    mem_normalizer_iff_map_conj.mp hN, hm _ hδ', weylAction_apply_inv_apply]

end CFSG.StandardType

namespace CFSG.StandardType.RCKC1
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.StandardType

public theorem rckGH_GGLongRoot_mem_roots {U : Type} [Group U] {D : UniversalRootDatum U}
    {γ : Fin D.rank → ℤ} (h : GGLongRoot D γ) : γ ∈ D.roots := by
  obtain ⟨w, γ₀, hγ₀, -, rfl⟩ := h
  exact CFSG.LieType.CurtisTits.weylAction_mem_roots hγ₀ w

end CFSG.StandardType.RCKC1

namespace CFSG.StandardType.ClassicalPosition.NbrLeaf
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.StandardType
open scoped commutatorElement

public lemma longRoot_mem_roots_univ {U : Type} [Group U] (D : UniversalRootDatum U)
    (γ : Fin D.rank → ℤ) (h : GGLongRoot D γ) : γ ∈ D.roots := by
  obtain ⟨w, γ₀, hγ₀, -, rfl⟩ := h
  exact CFSG.LieType.CurtisTits.weylAction_mem_roots hγ₀ w

end CFSG.StandardType.ClassicalPosition.NbrLeaf

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Spin
open scoped Matrix Pointwise

public theorem ggU_pOmegaPlus {n f : ℕ} (hn : 3 ≤ n) :
    ggU .POmegaPlus n f = ⟨spinGroup (quadPlus n (GaloisField 2 f)),
      plusDatum n (GaloisField 2 f) hn⟩ := by
  simp only [ggU, lieUniversal, hn, ↓reduceDIte]

end CFSG.StandardType

namespace CFSG.StandardType.RCKRP
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.StandardType

public theorem ggLongRoot_mem_roots {U : Type*} [Group U] {D : UniversalRootDatum U}
    {γ : Fin D.rank → ℤ} (h : GGLongRoot D γ) : γ ∈ D.roots := by
  obtain ⟨w, γ₀, hγ₀, -, rfl⟩ := h
  exact CFSG.LieType.CurtisTits.weylAction_mem_roots hγ₀ w

end CFSG.StandardType.RCKRP

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.ClassicalInvolution.WeakCT

public theorem ggU_divisible_eq_empty {t : StatedLieTag} {n f : ℕ}
    (ht : t = .PSL ∨ t = .POmegaPlus ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) :
    (ggU t n f).D.divisible = ∅ := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · cases n with
    | zero => simp only [ggU, lieUniversal]; rfl
    | succ m => simp only [ggU, lieUniversal]; rfl
  · by_cases hn : 3 ≤ n
    · have e : ggU .POmegaPlus n f =
          ⟨↥(spinGroup (Spin.quadPlus n (GaloisField 2 f))),
            Spin.plusDatum n (GaloisField 2 f) hn⟩ := by
        simp only [ggU, lieUniversal, hn, ↓reduceDIte]
      rw [e]
      rfl
    · have e : ggU .POmegaPlus n f = trivialUniversal := by
        simp only [ggU, lieUniversal, hn, ↓reduceDIte]
      rw [e]
      rfl
  · simp only [ggU, lieUniversal]
    rfl
  · simp only [ggU, lieUniversal]
    rfl
  · simp only [ggU, lieUniversal]
    rfl

end CFSG.StandardType
