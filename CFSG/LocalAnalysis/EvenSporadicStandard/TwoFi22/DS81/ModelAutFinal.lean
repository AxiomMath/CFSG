module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.ModelAssembly
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.ModelAutCent
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.ModelAutH
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoFi22.DS81.ModelAutXRank

public section

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81

open CFSG.Sporadic.Fi23

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem Cd_aut_cent :
    ∀ σ : MulAut ↥Cd, (∀ e ∈ E0, σ e = e) → ∃ x ∈ E0, σ = MulAut.conj x :=
  Cd_aut_cent_of_exists exists_centralizerCore_elementary_abelian

theorem fi22CoverAut :
    Fi22CoverAut :=
  ⟨CFSG.EvenSporadicStandard.TwoFi22.DS81.Cd_rank_proved, Cd_aut_cent⟩

end CFSG.EvenSporadicStandard.TwoFi22.DS81
