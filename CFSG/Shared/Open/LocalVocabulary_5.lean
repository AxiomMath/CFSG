module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.CardSupOfDisjointNormalizer

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open scoped TensorProduct

public lemma s16t_l4f_closure_pair_elemAbelian_nine {H : Type*} [Group H] {q₁ q₂ : H}
    (h₁ : q₁ ^ 3 = 1) (h₂ : q₂ ^ 3 = 1) (hne : q₁ ≠ 1) (hne₂ : q₂ ≠ 1)
    (hcomm : q₁ * q₂ = q₂ * q₁) (hdisj : Disjoint (Subgroup.zpowers q₁) (Subgroup.zpowers q₂)) :
    IsElemAbelian 3 (Subgroup.closure ({q₁, q₂} : Set H)) ∧
      Nat.card (Subgroup.closure ({q₁, q₂} : Set H)) = 9 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcomm' : ∀ x ∈ ({q₁, q₂} : Set H), ∀ y ∈ ({q₁, q₂} : Set H), x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact hcomm
    · exact hcomm.symm
    · rfl
  have hpw : ∀ x ∈ ({q₁, q₂} : Set H), x ^ 3 = 1 := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  refine ⟨IsElemAbelian.closure_of_commute hcomm' hpw, ?_⟩
  have hclosure : Subgroup.closure ({q₁, q₂} : Set H) =
      Subgroup.zpowers q₁ ⊔ Subgroup.zpowers q₂ := by
    rw [show ({q₁, q₂} : Set H) = {q₁} ∪ {q₂} from by ext x; simp [or_comm],
      Subgroup.closure_union, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure]
  rw [hclosure,
    CFSG.GorensteinWalter.card_sup_eq_mul_of_disjoint_of_le_normalizer _ _
      (zpowers_le_normalizer_of_comm hcomm) hdisj,
    Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime h₁ hne, orderOf_eq_prime h₂ hne₂]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
