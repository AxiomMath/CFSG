module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf exists_isSylowOf isSylowOf_of_card)
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_of_normalizer_le {p : ℕ} [Fact p.Prime] {S E M : Subgroup G}
    (hSE : IsSylowOf p S E) (hEM : E ≤ M) (hN : normalizer (S : Set G) ≤ E) :
    IsSylowOf p S M := by
  obtain ⟨Q, hQ⟩ := (hSE.isPGroup.comap_subtype (K := M)).exists_le_sylow
  obtain ⟨T, hT, hST⟩ : ∃ T : Subgroup G, IsSylowOf p T M ∧ S ≤ T :=
    ⟨(Q : Subgroup M).map M.subtype, ⟨Q, rfl⟩, fun x hx => ⟨⟨x, hEM (hSE.le hx)⟩, hQ hx, rfl⟩⟩
  by_cases hTS : S = T
  · exact hTS ▸ hT
  · exfalso
    have hgrow := pgroup_normalizer_strict_growth p Fact.out T S hT.isPGroup
      (lt_of_le_of_ne hST hTS)
    have heq : T ⊓ normalizer (S : Set G) = S :=
      hSE.eq_of_le (le_inf hST le_normalizer) (inf_le_right.trans hN) hT.isPGroup.to_inf_left
    exact hgrow.ne heq.symm

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_top_of_normalizer_le {p : ℕ} [Fact p.Prime] {M T : Subgroup G}
    (hT : CFSG.ABGLocalTools.IsSylowOf p T M) (hN : normalizer (T : Set G) ≤ M) :
    CFSG.ABGLocalTools.IsSylowOf p T ⊤ := by
  obtain ⟨S, hTS⟩ := hT.isPGroup.exists_le_sylow
  have hST : (S : Subgroup G) ≤ T := by
    by_contra hne
    obtain ⟨x, hxS, hxN, hxT⟩ :=
      r889_exists_mem_normalizer_of_lt S.isPGroup (lt_of_le_not_ge hTS hne)
    have hQ := hT.eq_of_le (le_inf hTS Subgroup.le_normalizer) (inf_le_right.trans hN)
      S.isPGroup.to_inf_left
    exact hxT (hQ ▸ ⟨hxS, hxN⟩)
  rw [CFSG.ABGLocalTools.isSylowOf_iff]
  refine ⟨le_top, hT.isPGroup, ?_⟩
  rw [Subgroup.relIndex_top_right, le_antisymm hTS hST]
  exact S.not_dvd_index

end CFSG.LocalAnalysis.RankThreeUC
