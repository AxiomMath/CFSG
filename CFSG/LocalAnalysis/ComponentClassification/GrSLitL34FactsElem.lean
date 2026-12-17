module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitConn
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.ComponentClassification.GrSLit.L34Facts

open CFSG Subgroup

variable {G : Type*} [Group G]

theorem isEightGroup_of_three [Finite G] {a b c : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b)
    (ha1 : a ≠ 1) (hb' : b ∉ zpowers a) (hc' : c ∉ zpowers b ⊔ zpowers a) :
    IsEightGroup (zpowers c ⊔ (zpowers b ⊔ zpowers a)) := by
  have hcomm_ba : ∀ x ∈ zpowers b, ∀ y ∈ zpowers a, x * y = y * x :=
    zpowers_cross_comm hab.symm
  have hcomm_c : ∀ x ∈ zpowers c, ∀ y ∈ zpowers b ⊔ zpowers a, x * y = y * x := by
    refine commute_sup_right ?_ ?_
    · exact zpowers_cross_comm hbc.symm
    · exact zpowers_cross_comm hac.symm
  have hE2 : IsElemTwo (zpowers b ⊔ zpowers a) :=
    (isElemTwo_zpowers hb).sup (isElemTwo_zpowers ha) hcomm_ba
  refine ⟨(isElemTwo_zpowers hc).sup hE2 hcomm_c, ?_⟩
  have hca : c ∈ normalizer ((zpowers b ⊔ zpowers a : Subgroup G) : Set G) :=
    modelB_mem_normalizer_of_comm fun y hy => hcomm_c c (mem_zpowers c) y hy
  have hba : b ∈ normalizer ((zpowers a : Subgroup G) : Set G) :=
    modelB_mem_normalizer_of_comm fun y hy => hcomm_ba b (mem_zpowers b) y hy
  rw [card_zpowers_sup_eq hc hca hc', card_zpowers_sup_eq hb hba hb',
    card_zpowers_of_sq ha ha1]

end CFSG.ComponentClassification.GrSLit.L34Facts
