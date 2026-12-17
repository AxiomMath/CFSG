module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.MIAut

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T171Sh

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.ComponentClassification.OuterAutomorphisms (innAutDerived)

@[expose] def InnAutDerivedInnDiag (F : TauCeti.LieTypeIndex → Prop) : Prop :=
  ∀ {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (J : Subgroup Γ) (a : Γ)
    (haJ : a ∈ Subgroup.normalizer (J : Set Γ)), p.Prime →
    IsQuasisimple (PQuot p J) → catalogIs (PSimple p J) (onLie F) →
    MI.indAut p J a haJ ∈ innAutDerived (PSimple p J) →
    InnDiagOn p (Subgroup.zpowers a) J

end CFSG.LocalAnalysis.GLTheoremA.T171Sh

end

namespace CFSG.StandardType
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA (chevQuotHom chevAut chevAut_chevQuotHom)
open CFSG.LocalAnalysis.GLTheoremA.MI

public theorem indAut_pow_eq_one {G : Type} [Group G] {q k : ℕ} {L : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (L : Set G)) (hgp : g ^ k = 1) :
    indAut q L g hg ^ k = 1 := by
  have e : (⟨g⁻¹, Subgroup.inv_mem _ hg⟩ : ↥(Subgroup.normalizer (L : Set G))) ^ k = 1 :=
    Subtype.ext (by simp [inv_pow, hgp])
  show chevAut q L ⟨g⁻¹, Subgroup.inv_mem _ hg⟩ ^ k = 1
  rw [← map_pow, e, map_one]

end CFSG.StandardType
