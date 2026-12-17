module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.KC.G2Three.Sec1T3
open Subgroup
open CFSG.Open
open scoped commutatorElement

public theorem isElemAbelian_iff_sq {H : Type*} [Group H] {E : Subgroup H} :
    IsElemAbelian 2 E ↔ ∀ x ∈ E, x * x = 1 := by
  have e : ∀ x : H, x ^ 2 = 1 ↔ x * x = 1 := fun x => by rw [pow_two]
  refine ⟨fun h x hx => (e x).1 (h.2 x hx), fun h => ?_⟩
  have h2 : ∀ x ∈ E, x ^ 2 = 1 := fun x hx => (e x).2 (h x hx)
  exact ⟨isMulCommutative_of_sq_eq_one h2, h2⟩

end CFSG.KC.G2Three.Sec1T3
