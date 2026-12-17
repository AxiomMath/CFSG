module

public import CFSG.Quasithin.Background.A1cTransferVariants
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace CFSG.ProperTwoGeneratedCore.Lemma37

open scoped commutatorElement

variable {J : Type*} [Group J]

theorem commutatorElement_mem_of_sq_mem {N : Subgroup J} (h : ∀ x : J, x ^ 2 ∈ N) (a b : J) :
    ⁅a, b⁆ ∈ N := by
  have hab : ⁅a, b⁆ = (a * a) * ((a⁻¹ * b) * (a⁻¹ * b)) * (b⁻¹ * b⁻¹) := by
    rw [commutatorElement_def]; group
  rw [hab, ← pow_two, ← pow_two, ← pow_two]
  exact N.mul_mem (N.mul_mem (h _) (h _)) (h _)

theorem exists_conj_mem_of_relIndex_eq_two [Finite J] (hperf : commutator J = ⊤) (Q : Sylow 2 J)
    {H : Subgroup J} (hHQ : H ≤ Q) (hH : H.relIndex (Q : Subgroup J) = 2) {y : J}
    (hy : orderOf y = 2) : ∃ g : J, g⁻¹ * y * g ∈ H := by
  by_contra hne
  push Not at hne
  obtain ⟨N, -, hsq, hyN⟩ := CFSG.Quasithin.thompson_transfer_exists_normal Q hHQ hH hy hne
  apply hyN
  have hle : commutator J ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    exact commutatorElement_mem_of_sq_mem hsq a b
  rw [hperf] at hle
  exact hle (Subgroup.mem_top y)

theorem mem_center_of_cyclic_index_two [Finite J] (hperf : commutator J = ⊤)
    (hZ : IsPGroup 2 (Subgroup.center J)) (hZne : Subgroup.center J ≠ ⊥) (Q : Sylow 2 J) {x : J}
    (hxQ : x ∈ (Q : Subgroup J)) (hx : (Subgroup.zpowers x).relIndex (Q : Subgroup J) = 2)
    (hZx : Subgroup.center J ≤ Subgroup.zpowers x) {y : J} (hy : orderOf y = 2) :
    y ∈ Subgroup.center J := by
  obtain ⟨u, huZ, hu⟩ := ABGTheoremB.exists_orderOf_eq_two hZ hZne
  have hle : Subgroup.zpowers x ≤ Q := (Subgroup.zpowers_le).mpr hxQ
  obtain ⟨g, hg⟩ := exists_conj_mem_of_relIndex_eq_two hperf Q hle hx hy
  have hord : orderOf (g⁻¹ * y * g) = 2 := by
    rw [SemiconjBy.orderOf_eq g (x := g⁻¹ * y * g) (y := y) (by
      simp only [SemiconjBy]; group)]
    exact hy
  have heq := LocalAnalysis.UniquenessCase.UC22.eq_of_orderOf_two_of_isCyclic (Subgroup.isCyclic_zpowers x) hg (hZx huZ) hord hu
  have hy' : y = g * u * g⁻¹ := by rw [← heq]; group
  rw [hy', Subgroup.mem_center_iff.mp huZ g, mul_inv_cancel_right]
  exact huZ

end CFSG.ProperTwoGeneratedCore.Lemma37
