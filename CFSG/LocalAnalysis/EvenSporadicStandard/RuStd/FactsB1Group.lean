module

public import CFSG.LocalAnalysis.EvenSporadicStandard.RuStd.Facts

public section

namespace CFSG.EvenSporadicStandard.RuStd

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutatorElement_mem_derivedCentralizer {u g h : G}
    (hg : g ∈ centralizer ({u} : Set G)) (hh : h ∈ centralizer ({u} : Set G)) :
    ⁅g, h⁆ ∈ derivedCentralizer u := by
  refine ⟨⁅(⟨g, hg⟩ : centralizer ({u} : Set G)), ⟨h, hh⟩⁆, ?_, rfl⟩
  rw [_root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end CFSG.EvenSporadicStandard.RuStd
