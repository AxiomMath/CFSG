module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueUSporadic
import CFSG.LocalAnalysis.ComponentClassification.CatLeafBasic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.ComponentClassification.HarrisLit.N36
open CFSG
open Subgroup
open CFSG.Blueprint

public theorem mulAut_oddCore_eq_bot {s : TauCeti.SporadicName}
    (hs : CatalogueU.SporadicOddCoreFree s) {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ a b : S, a * b ≠ b * a) (e : S ≃* NativeSporadic.Carrier s) (i : MulAut S)
    (hi : orderOf i = 2) : CFSG.oddCore (centralizer ({i} : Set (MulAut S))) = ⊥ := by
  have hF := CatLeaf.generalizedFitting_mulAut_eq_range hna
  have hκ := conj_injective_of_simple hna
  let eI : CFSG.generalizedFitting (MulAut S) ≃* S :=
    (MulEquiv.subgroupCongr hF).trans (MonoidHom.ofInjective hκ).symm
  have : IsSimpleGroup (CFSG.generalizedFitting (MulAut S)) := eI.isSimpleGroup
  have hnc : ∃ a b : CFSG.generalizedFitting (MulAut S), a * b ≠ b * a := by
    obtain ⟨x, y, hxy⟩ := hna
    exact ⟨eI.symm x, eI.symm y, fun h => hxy (eI.symm.injective (by rw [map_mul, map_mul, h]))⟩
  exact hs (MulAut S) inferInstance hnc ⟨eI.trans e⟩ i hi

end CFSG.ComponentClassification.HarrisLit.N36
