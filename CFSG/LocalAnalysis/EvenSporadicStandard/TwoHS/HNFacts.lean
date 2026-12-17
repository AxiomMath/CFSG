module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.Defs
public import CFSG.Sporadic.SmallOddCore.HSAut
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.EvenSporadicStandard.TwoHS

open Subgroup CFSG.Blueprint CFSG.Blueprint.NativeSporadic

@[expose] def HNCentralizerFacts : Prop :=
  ∃ z₀ : Carrier .HN, orderOf z₀ = 2 ∧
    ∃ E : Subgroup (centralizer ({z₀} : Set (Carrier .HN))),
      IsHSCover (centralizer ({z₀} : Set (Carrier .HN))) E ∧ E.index = 2 ∧
      ∀ g : centralizer ({z₀} : Set (Carrier .HN)), g ∉ E → g ^ 2 ∈ centralizer (E : Set _) →
        g ^ 2 = 1

theorem isComponent_of_isHSCover
    {H : Type} [Group H] {E : Subgroup H} (h : IsHSCover H E) : CFSG.IsComponent E := by
  obtain ⟨e⟩ := h.quotient
  exact ⟨⟨h.perfect, simple_of_equiv e CFSG.Sporadic.HS.isSimpleGroup_HS,
    exists_noncomm_of_mulEquiv e CFSG.Sporadic.SmallOddCore.hs_not_comm⟩,
    h.normal.isSubnormal⟩

end CFSG.EvenSporadicStandard.TwoHS
