module

public import CFSG.Assembly.Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

open CFSG.Open

namespace CFSG.ComponentClassification.ElementaryInvolutionExtension

theorem extend {G : Type*} [Group G] [Finite G] (elementary : Subgroup G)
    (helementary : IsElemAbelian 2 elementary) (rank : ℕ) (hcard : Nat.card elementary = 2 ^ rank)
    (involution : G) (horder : orderOf involution = 2) (houtside : involution ∉ elementary)
    (hcommutes : ∀ member ∈ elementary, Commute member involution) :
    IsElemAbelian 2 (elementary ⊔ Subgroup.zpowers involution) ∧
      Nat.card ↥(elementary ⊔ Subgroup.zpowers involution) = 2 ^ (rank + 1) := by
  let cyclic := Subgroup.zpowers involution
  have hcyclicSquare : ∀ member ∈ cyclic, member ^ 2 = 1 := by
    intro member hmember
    rcases cyclic_cases involution horder member hmember with hone | heq
    · rw [hone, one_pow]
    · rw [heq, ← horder]
      exact pow_orderOf_eq_one involution
  have hcommuting : ∀ first : elementary, ∀ second : cyclic, Commute first.val second.val := by
    intro first second
    rcases cyclic_cases involution horder second.val second.property with hone | heq
    · rw [hone]
      exact Commute.one_right _
    · rw [heq]
      exact hcommutes first.val first.property
  let multiplication := elementary.subtype.noncommCoprod cyclic.subtype hcommuting
  have hrange : multiplication.range = elementary ⊔ cyclic := by
    exact (MonoidHom.noncommCoprod_range elementary.subtype cyclic.subtype hcommuting).trans
      (congrArg₂ (fun first second : Subgroup G => first ⊔ second)
        (Subgroup.range_subtype elementary) (Subgroup.range_subtype cyclic))
  have hdisjoint : Disjoint elementary cyclic := by
    apply Subgroup.disjoint_def.mpr
    intro member hfirst hsecond
    rcases cyclic_cases involution horder member hsecond with hone | heq
    · exact hone
    · exact (houtside (heq ▸ hfirst)).elim
  have hinjective : Function.Injective multiplication := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_antisymm _ bot_le
    intro pair hpair
    have hproduct : pair.1.val * pair.2.val = 1 := hpair
    have heq : pair.1.val = pair.2.val⁻¹ := (eq_inv_iff_mul_eq_one).mpr hproduct
    have hfirst : pair.1.val = 1 := Subgroup.disjoint_def.mp hdisjoint pair.1.property
      (heq ▸ cyclic.inv_mem pair.2.property)
    have hsecond : pair.2.val = 1 := by simpa only [hfirst, one_mul] using hproduct
    apply Subgroup.mem_bot.mpr
    exact Prod.ext (Subtype.ext hfirst) (Subtype.ext hsecond)
  have hsurjective : Function.Surjective multiplication.rangeRestrict := multiplication.rangeRestrict_surjective
  have hrangeElementary : IsElemAbelian 2 multiplication.range := by
    refine ⟨isMulCommutative_iff.mpr ?_, ?_⟩
    · intro first second
      obtain ⟨firstPair, rfl⟩ := hsurjective first
      obtain ⟨secondPair, rfl⟩ := hsurjective second
      rw [← map_mul, ← map_mul]
      apply congrArg multiplication.rangeRestrict
      let : IsMulCommutative elementary := helementary.1
      exact mul_comm' firstPair secondPair
    · intro member hmember
      obtain ⟨pair, hpair⟩ := MonoidHom.mem_range.mp hmember
      rw [← hpair, ← map_pow]
      have hpairSquare : pair ^ 2 = 1 := Prod.ext
        (Subtype.ext (helementary.2 pair.1.val pair.1.property))
        (Subtype.ext (hcyclicSquare pair.2.val pair.2.property))
      rw [hpairSquare, map_one]
  have hsize : Nat.card multiplication.range = 2 ^ (rank + 1) := by
    have hinjectiveRange : Function.Injective multiplication.rangeRestrict :=
      MonoidHom.rangeRestrict_injective_iff.mpr hinjective
    rw [← Nat.card_congr (MulEquiv.ofBijective multiplication.rangeRestrict
      ⟨hinjectiveRange, hsurjective⟩).toEquiv, Nat.card_prod, hcard, Nat.card_zpowers, horder, pow_succ]
  exact ⟨hrange ▸ hrangeElementary, hrange ▸ hsize⟩

end CFSG.ComponentClassification.ElementaryInvolutionExtension
