module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.NoncommCoprod

namespace CFSG
open Equiv
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem card_sup_eq_mul {A B : Subgroup K} (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hinf : A ⊓ B = ⊥) : Nat.card (A ⊔ B : Subgroup K) = Nat.card A * Nat.card B := by
  have hc : ∀ (a : A) (b : B), Commute (A.subtype a) (B.subtype b) := fun a b => hAB a a.2 b b.2
  have hrange : (MonoidHom.noncommCoprod A.subtype B.subtype hc).range = A ⊔ B := by
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  have hinj : Function.Injective (MonoidHom.noncommCoprod A.subtype B.subtype hc) := by
    rw [MonoidHom.noncommCoprod_injective]
    refine ⟨A.subtype_injective, B.subtype_injective, ?_⟩
    rw [range_subtype, range_subtype, disjoint_iff]
    exact hinf
  rw [← hrange, ← Nat.card_prod]
  exact Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm

end CFSG
