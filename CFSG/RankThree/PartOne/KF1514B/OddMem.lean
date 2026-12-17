module

public import CFSG.RankThree.PartOne.KF1514B.Geom
public import CFSG.RankThree.PartOne.S11d.OrthDicksonOmega
import CFSG.Mathlib.GroupTheory.OrderOfElement

set_option linter.unusedSectionVars false

public section

namespace CFSG.RankThree.PartOne.KF1514B

open CFSG CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
  CFSG.ClassicalGroups.Orthogonal QuadraticMap CFSG.RankThree.OrthogonalInvolutions Module

variable {K : Type} [Field K] [Finite K] [CharP K 2] {b c : K} [AnisoPair b c]

theorem odd_mem_G0 {g : Vt K ≃ₗ[K] Vt K}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup (quadTail 3 (minusTailForm K b c)))
    (hodd : Odd (orderOf g)) : g ∈ G0 b c := by
  have hQ := nondegenerate_polarBilin_quadTail (r := 3)
    (nondegenerate_minusTailForm (AnisoPair.hirr (b := b) (c := c)))
  have hT : ∃ T : Submodule K (Vt K), finrank K T = 3 ∧
      ∀ x ∈ T, quadTail 3 (minusTailForm K b c) x = 0 :=
    ⟨tailFlag K (Fin 2 → K) 3 3, finrank_tailFlag le_rfl,
      fun _ hx => quadTail_eq_zero_of_mem_tailFlag hx⟩
  have hder := (CFSG.RankThree.Classical.orthDerived_eq_and_le_closure hQ hT).1
  have hΩ : CFSG.RankThree.Classical2.orthDerived (quadTail 3 (minusTailForm K b c)) =
      omegaGroup (quadTail 3 (minusTailForm K b c)) hQ :=
    le_antisymm (CFSG.RankThree.PartOne.FieldFix.orthDerived_le_omegaGroup hQ)
      (CFSG.RankThree.PartOne.FieldFix.omegaGroup_le_orthDerived hQ hT)
  have hidx := relIndex_omegaGroup (quadTail 3 (minusTailForm K b c)) hQ
  have := mem_of_odd_of_relIndex_eq_two hidx hg hodd
  rw [← hΩ, hder] at this
  exact this

end CFSG.RankThree.PartOne.KF1514B
