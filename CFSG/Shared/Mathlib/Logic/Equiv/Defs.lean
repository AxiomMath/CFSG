module

public import Mathlib.Logic.Equiv.Defs
import CFSG.Mathlib.Logic.Relation

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem eqvGen_equiv_iff {X : Type*} {r : X → X → Prop} (e : X ≃ X)
    (hr : ∀ x y, r (e x) (e y) ↔ r x y) (x y : X) :
    Relation.EqvGen r (e x) (e y) ↔ Relation.EqvGen r x y := by
  refine ⟨fun h => ?_, eqvGen_map e fun x y h => (hr x y).2 h⟩
  have := eqvGen_map e.symm (fun a b h => (hr (e.symm a) (e.symm b)).1 (by simpa using h)) h
  simpa using this

end CFSG.HardMathSupport.Timmesfeld.LangTorus
