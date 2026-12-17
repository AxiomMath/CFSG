module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Interface

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog
open scoped commutatorElement

theorem commutatorElement_mem_centerOf {C : Type*} [Group C] {Q : Subgroup C}
    (hQ : IsPlusExtraspecial 4 Q) {y w : C} (hy : y ∈ Q) (hw : w ∈ Q) :
    ⁅y, w⁆ ∈ centerOf Q := by
  have hExt : CFSG.IsExtraspecial 2 ↥Q := hQ.1
  have hcomm : _root_.commutator ↥Q ≤ Subgroup.center ↥Q := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    have := hExt.quotient_elementary_abelian
    infer_instance
  have hc : ⁅(⟨y, hy⟩ : ↥Q), (⟨w, hw⟩ : ↥Q)⁆ ∈ Subgroup.center ↥Q :=
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [commutatorElement_def]
    exact Q.mul_mem (Q.mul_mem (Q.mul_mem hy hw) (Q.inv_mem hy)) (Q.inv_mem hw)
  · rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 := Subgroup.mem_center_iff.mp hc ⟨h, hh⟩
    exact congrArg Subtype.val h1

end CFSG.EvenSporadicStandard.HNRecog.Section3
