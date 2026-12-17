module

public import Certificates.Data.CFSGNative.MonsterAxis.Cover
public import Mathlib.Logic.Relation
public import Aesop.BuiltinRules
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.SetLike

public section

namespace CFSG.KC.AxisPlane

@[expose] def orbitOf (m : ℕ) (f : ℕ → ℕ → ℕ) (s : ℕ) : Set ℕ :=
  {v | Relation.ReflTransGen (fun a b => ∃ g < m, b = f g a) s v}

@[expose] def natOrbit (rows : Array (Array ℕ)) (s : ℕ) : Set ℕ :=
  orbitOf rows.size (CFSG.Monster.AxisCount.Native.Cover.cvImg rows) s

end CFSG.KC.AxisPlane

end

namespace CFSG

public theorem tenLinAux_reflTransGen_imp {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b)
    {a b : α} (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

end CFSG

namespace CFSG.StandardType

public theorem tenLinAux_reflTransGen_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop}
    (F : α → β) (h : ∀ a b, r a b → p (F a) (F b)) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p (F a) (F b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact ih.tail (h _ _ hbc)

end CFSG.StandardType
