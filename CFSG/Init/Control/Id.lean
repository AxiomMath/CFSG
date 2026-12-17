module
public import Init.Control.Id
public import Init.Core


/-!
# Supplementary lemmas for `Init.Control.Id`

Lemmas about notions from `Init.Control.Id` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem idBind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then pure (ForInStep.yield a) else pure (ForInStep.yield b) : Id (ForInStep β)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem loop_bind {β γ : Type} {P : β → Prop} {R : γ → Prop} (x : Id β) (f : β → Id γ)
    (hx : P x) (hf : ∀ b, P b → R (f b)) : R (x >>= f) := hf x hx

section

theorem dite_yield {β : Type} (c : Prop) [Decidable c] (a : c → β) (b : ¬c → β) :
    (if h : c then (pure (ForInStep.yield (a h)) : Id (ForInStep β))
      else pure (ForInStep.yield (b h))) =
      pure (ForInStep.yield (if h : c then a h else b h)) := by
  split <;> rfl

theorem run_pure_eq {α : Type} (a : α) : Id.run (pure a : Id α) = a := rfl

end

end CFSG
