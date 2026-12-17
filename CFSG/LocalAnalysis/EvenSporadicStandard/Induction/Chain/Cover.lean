module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Hyp31
public import CFSG.LieType.CurtisTits.Conclusion
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Chain.Order
public import CFSG.Milestones.OO_odd_order_solvable
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Milestones.OO_odd_order_solvable

public section

namespace CFSG.EvenSporadicStandard.Induction

open Subgroup Relation CFSG.EvenSporadicStandard.Solomon78

variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem cqOrd_eq_of_central_cover {M K₁ : Subgroup H} [Group.IsPerfect ↥M] (π : ↥M →* ↥K₁)
    (hπ : Function.Surjective π) (hker : π.ker ≤ center ↥M) : cqOrd M = cqOrd K₁ := by
  obtain ⟨e⟩ := cqEquiv_of_cover π hπ hker
  exact Nat.card_congr e.toEquiv

theorem not_exc_of_central_cover {IsK IsL : GroupClass} (hrow : Hyp31Row IsK IsL)
    {K₁ M : Subgroup H} (hK₁q : CFSG.IsQuasisimple ↥K₁) (hMq : CFSG.IsQuasisimple ↥M)
    (hK₁ : IsK (↥K₁ ⧸ CFSG.oddCore ↥K₁)) (π : ↥M →* ↥K₁) (hπ : Function.Surjective π)
    (hker : π.ker ≤ center ↥M) :
    ¬ Nonempty ((↥M ⧸ center ↥M) ≃* alternatingGroup (Fin 7)) ∧
      ¬ ∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ CFSG.Blueprint.LieModel (↥M ⧸ center ↥M) .PSL 2 p f := by
  have : Group.IsPerfect ↥M := hMq.1
  have : Group.IsPerfect ↥K₁ := hK₁q.1
  obtain ⟨e₁⟩ := cqEquiv_of_cover π hπ hker
  obtain ⟨e₂⟩ := cqEquiv_of_cover (QuotientGroup.mk' (CFSG.oddCore ↥K₁))
    (QuotientGroup.mk'_surjective _) (by
      rw [QuotientGroup.ker_mk']
      exact Hyp.oddCore_le_center hK₁q)
  have e := e₁.trans e₂
  obtain ⟨hA, hL⟩ := hrow.K_not_exc _ hK₁
  refine ⟨fun ⟨f⟩ => hA ⟨e.symm.trans f⟩, fun ⟨p, f, hp, hp2, hmodel⟩ => hL ⟨p, f, hp, hp2, ?_⟩⟩
  exact Blueprint.LieModel.of_mulEquiv e hmodel

end CFSG.EvenSporadicStandard.Induction
