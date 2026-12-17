module

public import CFSG.LocalAnalysis.ComponentClassification.InvolutionFixedPoints
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.ComponentClassification.TwoActionFixedInvolution

@[expose, instance_reducible] noncomputable def action {A G : Type*} [Group A] [Group G]
    (homomorphism : A →* MulAut G) : MulAction A {member : G // orderOf member = 2} where
  smul actor member := ⟨(homomorphism actor) member.val,
    (orderOf_injective (homomorphism actor).toMonoidHom (homomorphism actor).injective member.val).trans member.property⟩
  one_smul member := Subtype.ext (congrArg (fun automorphism : MulAut G => automorphism member.val) homomorphism.map_one)
  mul_smul first second member := Subtype.ext
    (congrArg (fun automorphism : MulAut G => automorphism member.val) (homomorphism.map_mul first second))

theorem exists_fixed {A G : Type*} [Group A] [Group G] [Finite G]
    (htwo : IsPGroup 2 A) (heven : Even (Nat.card G)) (homomorphism : A →* MulAut G) :
    ∃ member : G, orderOf member = 2 ∧ ∀ actor : A, (homomorphism actor) member = member := by
  let := action homomorphism
  have hnot : ¬ 2 ∣ Nat.card {member : G // orderOf member = 2} := by
    have hodd := Nat.odd_iff.mp (involution_card_odd heven)
    intro hdivides
    have heven := Nat.mod_eq_zero_of_dvd hdivides
    omega
  obtain ⟨member, hfixed⟩ := htwo.nonempty_fixed_point_of_prime_not_dvd_card
    {member : G // orderOf member = 2} hnot
  exact ⟨member.val, member.property,
    fun actor => congrArg Subtype.val (MulAction.mem_fixedPoints.mp hfixed actor)⟩

end CFSG.ComponentClassification.TwoActionFixedInvolution
