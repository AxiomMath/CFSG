module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.LocalAnalysis.RankThreeTheoremC.PSLTwoPElements
import CFSG.Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.IsPerfect

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
open Subgroup
open scoped MatrixGroups commutatorElement
open CFSG.LocalAnalysis.RankThreeTheoremC (eq_one_of_commute_of_mulEquiv_psl_two)

public theorem commutator_eq_self_psl_pt {H : Type} [Group H] {q m : ℕ} [Fact q.Prime]
    (hq5 : 5 ≤ q) (hm : 3 ≤ m) {L : Subgroup H} (e : L ≃* PSL(2, GaloisField q m)) :
    ⁅L, L⁆ = L := by
  have : IsSimpleGroup PSL(2, GaloisField q m) := isSimpleGroup_psl_pt hq5 hm
  have : IsSimpleGroup L := e.isSimpleGroup
  rw [← Subgroup.isPerfect_iff, Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator L) with h | h
  · exfalso
    obtain ⟨l, hl1⟩ := exists_ne (1 : L)
    refine hl1 (Subtype.ext (eq_one_of_commute_of_mulEquiv_psl_two e l.2 fun g hg => ?_))
    have hmem : ⁅(⟨g, hg⟩ : L), l⁆ ∈ commutator L := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact congrArg Subtype.val hmem
  · exact h

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
