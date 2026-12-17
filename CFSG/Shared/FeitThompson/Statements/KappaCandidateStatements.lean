module

public import CFSG.FeitThompson.Statements.KappaCandidateStatements
import CFSG.FeitThompson.Local.TwoCoreMixedSaturationMeasure
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.FeitThompson
open CFSG.FeitThompson.Prep03
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem sat_eq_conjugatesOfSet (S : Set G) : sat S = Group.conjugatesOfSet S := by
  rw [conjugatesOfSet_eq_iUnion]
  rfl

end CFSG.FeitThompson

namespace CFSG.FeitThompson
open Subgroup
open _root_.CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem natCard_of_isDirect [Finite G] {X Y W : Subgroup G} (h : Prep03.IsDirect X Y W) :
    Nat.card X = Nat.card Y * Nat.card W := by
  obtain ⟨-, -, hsup, hinf, hcomm⟩ := h
  have hc : ∀ x ∈ Y, ∀ y ∈ W, Commute x y := by
    intro x hx y hy
    exact ((mem_centralizer_iff.1
      ((Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm) hx)) y hy).symm
  exact natCard_of_coe_eq_mul (by rw [← hsup]; exact coe_sup_eq_mul_of_commute hc) hinf

end CFSG.FeitThompson
