module

public import CFSG.RankThree.PartTwo.Sec21.FF81Defs
import CFSG.RankThree.PartTwo.Sec21.FF81J

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S59
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G] {b : G} {L : Subgroup G} {B : Subgroup G} {b₁ : G} {b₂ : G} {b₃ : G}

public theorem orderOf_β (hB : FF81Basis b L B b₁ b₂ b₃) : orderOf (β' b₂ b₃) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨⟨h1, h2, h3⟩, ⟨h12, h13, h23⟩⟩ := triple_facts hB.elem
  have hE : IsElemAb 3 3 (Subgroup.closure ({b₂, b₃, b₁} : Set G)) :=
    (isElemAb_perm (isElemAb_perm hB.elem).2.2).2.2
  have hne := ne_of_basis hE
  have hb3inv : b₃ ^ 2 = b₃⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h3])
  refine orderOf_eq_prime ?_ ?_
  · show (b₂ * b₃ ^ 2) ^ 3 = 1
    rw [(Commute.mul_pow (show Commute b₂ (b₃ ^ 2) from (Commute.pow_right h23 2)) 3), h2,
      ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, h3, one_pow, one_mul]
  · intro h
    apply hne
    left
    show b₂ = b₃
    have : b₂ * b₃⁻¹ = 1 := by rw [← hb3inv]; exact h
    exact mul_inv_eq_one.mp this

end CFSG.RankThree.PartTwo.Sec21.FF81.S59
