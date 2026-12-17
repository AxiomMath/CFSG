module

public import CFSG.Quasithin.Vol2.Ch1Lem125
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeBasicBase
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.QuasithinUnique.Vol2Native

open CFSG.Open CFSG.LieType.BorelTits
open CFSG.Quasithin hiding lemma_1_2_1_one lemma_1_2_1_two lemma_1_2_4_exists lemma_1_2_4_unique
  lemma_1_2_4_existsUnique normal_conjClosure_of_pCoreOf_ne_bot lemma_1_2_5_exists lemma_1_2_5
  lemma_1_2_5_of_relIndex_eq_two
open scoped commutatorElement

section Ambient

variable {G : Type} [Group G] [Finite G]

theorem lemma_1_2_5_exists (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h39 : A39ForSQTKCat)
    {H S R L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hRS : R ≤ S)
    (hidx : R.relIndex S ≤ 2) (hL : quasithinIsLocal R L) (hLH : L ≤ H) :
    ∃ K ∈ cComp H, L ≤ K :=
  Quasithin.lemma_1_2_5_exists_of_a3_sq hS hRS hidx hL hLH
    (h37 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH))
    (h37 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hL.2.2.2)) (lemma_1_2_1_one hK h39 hH)

theorem lemma_1_2_5 (hK : LocalSQTK G) (h37 : A37ForSQTKCat) (h39 : A39ForSQTKCat)
    {H S R L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H) (hRS : R ≤ S)
    (hidx : R.relIndex S ≤ 2) (hL : quasithinIsLocal R L) (hLH : L ≤ H) :
    ∃! K, K ∈ cComp H ∧ L ≤ K := by
  obtain ⟨K, hK', hLK⟩ := lemma_1_2_5_exists hK h37 h39 hH hS hRS hidx hL hLH
  refine ⟨K, ⟨hK', hLK⟩, fun K' hK'' => ?_⟩
  exact CFSG.Quasithin.lemma_1_2_4_unique
    (h37 _ (sqtkHypCat_quotient_of_pCoreOf_ne_bot hK hH)) (mem_lFamily_of_isLocal hL) hK''.1 hK'
    hK''.2 hLK

theorem lemma_1_2_5_of_relIndex_eq_two (hK : LocalSQTK G) (h37 : A37ForSQTKCat)
    (h39 : A39ForSQTKCat) {H S R L : Subgroup G} (hH : pCoreOf 2 H ≠ ⊥) (hS : IsSylowTwoOf S H)
    (hRS : R ≤ S) (hidx : R.relIndex S = 2) (hL : quasithinIsLocal R L) (hLH : L ≤ H) :
    ∃! K, K ∈ cComp H ∧ L ≤ K :=
  lemma_1_2_5 hK h37 h39 hH hS hRS hidx.le hL hLH

end Ambient

end CFSG.QuasithinUnique.Vol2Native
