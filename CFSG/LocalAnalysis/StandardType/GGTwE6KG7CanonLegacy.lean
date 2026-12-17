module

public import CFSG.Assembly.LargeEvenDefs
import CFSG.LocalAnalysis.StandardType.GGRawAutRestSmall
import CFSG.LocalAnalysis.StandardType.GGRecipeFieldExc
public import Certificates.Certificate45
public import Certificates.Certificate46
public import Certificates.Certificate47
public import Certificates.Certificate48
public import Certificates.Certificate49
public import Certificates.Certificate50
public import Certificates.Certificate51
public import Certificates.Certificate52
public import Certificates.Certificate53
public import Certificates.Certificate54
public import Certificates.Certificate55
public import Certificates.Certificate56
public import Certificates.Certificate57
public import Certificates.Certificate58
public import Certificates.Certificate59
public import Certificates.Certificate60
public import Certificates.Certificate61
public import Certificates.Certificate62
public import Certificates.Certificate63
public import Certificates.Certificate64
public import Certificates.Certificate65
public import Certificates.Certificate66
public import Certificates.Certificate67
public import Certificates.Certificate68
public import Certificates.Certificate69
public import Certificates.Certificate70
public import Certificates.Certificate71
public import Certificates.Certificate72
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate2264
public import Certificates.Certificate2268
public import Certificates.Certificate8033
public import CFSG.LocalAnalysis.SectionRank.Sporadic.TitsGen
public import CFSG.Perm.ChainSpec
public import CFSG.Quasithin.Background.G2UGroupsInputs
public import CFSG.Sporadic.Schreier.TitsAbelCheckInputs
public import CFSG.Sporadic.Schreier.TitsPrimCheckInputs
public meta import Certificates.Data.CFSGNative.SectionRank.TitsChain

public section

namespace CFSG.StandardType.TwE6KG7

open CFSG CFSG.Assembly

private theorem kg7canon_induces_pow_three {R : Type} [Group R] {Kc : Subgroup R}
    {φ : MulAut R} (hφ : ∀ x ∈ Kc, φ x ∈ Kc) (hφ3 : φ ^ 3 = 1)
    {R' : Type} [Group R'] {θ : ↥Kc ⧸ Subgroup.center ↥Kc ≃* R'} {ψ : MulAut R'}
    (hind : LargeEvenInduces θ (fun l l' : ↥Kc => (l' : R) = φ l) ψ) : ψ ^ 3 = 1 := by
  let f : ↥Kc → ↥Kc := fun l => ⟨φ (l : R), hφ (l : R) l.2⟩
  have hf3 : ∀ l : ↥Kc, f (f (f l)) = l := by
    intro l
    apply Subtype.ext
    have hφ3' : φ * φ * φ = 1 := by rw [← pow_three']; exact hφ3
    have h := congrArg (fun e : MulAut R => e (l : R)) hφ3'
    simp only [MulAut.mul_apply, MulAut.one_apply] at h
    simpa [f] using h
  rw [pow_three']
  ext y
  obtain ⟨q, rfl⟩ := θ.surjective y
  obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.one_apply, hind l (f l) rfl,
    hind (f l) (f (f l)) rfl, hind (f (f l)) (f (f (f l))) rfl, hf3 l]

theorem legacyMarking_of_canonical_induces
    {R : Type} [Group R] {Kc : Subgroup R}
    {φ : MulAut R} (hφ : ∀ x ∈ Kc, φ x ∈ Kc) (hφ3 : φ ^ 3 = 1)
    (h : CFSG.Assembly.LargeEvenMarking ↥Kc fun _ _ _ I _ θ =>
      ∃ ψ ∈ I, LargeEvenInduces θ (fun l l' : ↥Kc => (l' : R) = φ l) ψ) :
    CFSG.StandardType.LargeEvenMarking ↥Kc fun _ _ _ I _ θ =>
      ∃ ψ ∈ I, LargeEvenInduces θ (fun l l' : ↥Kc => (l' : R) = φ l) ψ := by
  obtain ⟨hc, lab, hlab, hraw⟩ := h
  refine ⟨hc, lab, hlab, ?_⟩
  refine largeEvenRawDatum_legacy_of_canonical hraw ?_ ?_
  · intro K _ _ hK hQ
    obtain ⟨hs, hna, θ, ψ, _, hind⟩ := hQ
    refine ⟨hs, hna, θ, ψ, ?_, hind⟩
    have hψ3 : ψ ^ 3 = 1 := kg7canon_induces_pow_three hφ hφ3 hind
    obtain ⟨r, rfl⟩ := RawAutSmall.mem_inner_g2der hK hna ⟨1, rfl⟩ hψ3
    exact conj_mem_chevIDImage _ r
  · intro a K _ _ ha hK hQ
    obtain ⟨hs, hna, θ, ψ, _, hind⟩ := hQ
    refine ⟨hs, hna, θ, ψ, ?_, hind⟩
    have hψ3 : ψ ^ 3 = 1 := kg7canon_induces_pow_three hφ hφ3 hind
    obtain ⟨r, rfl⟩ := RawAut.mem_inner_of_isPGroup_outer
      (RawAutSmall.isPGroup_outer_twF4der ha hK) ⟨1, rfl⟩ hψ3
    exact conj_mem_chevIDImage _ r

end CFSG.StandardType.TwE6KG7
