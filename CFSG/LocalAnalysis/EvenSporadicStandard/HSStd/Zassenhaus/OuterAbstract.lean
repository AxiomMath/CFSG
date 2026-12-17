module

public import CFSG.Open.Defs

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

open Subgroup CFSG.Open
open scoped commutatorElement

variable {X : Type*} [Group X]

section Good

variable [Finite X] {A : Subgroup X} {τ : X}

structure GoodData (A : Subgroup X) (τ : X) : Prop where
  sq : τ * τ = 1
  ne : τ ≠ 1
  cent : τ ∈ centralizer (A : Set X)
  H1 : ∀ y : X, y * τ = τ * y → y ∈ normalizer (A : Set X)
  H2 : ∀ w w' : X, w * τ = τ * w → w' * τ = τ * w' → ⁅w, w'⁆ ∈ A
  H3 : ∀ y ∈ centralizer (A : Set X), y * τ = τ * y → y ∈ zpowers τ

end Good

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
