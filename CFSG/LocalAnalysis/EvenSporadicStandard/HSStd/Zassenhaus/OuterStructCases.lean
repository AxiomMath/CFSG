module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.PartA.S8Layer
public import CFSG.Assembly.Defs

public section

set_option linter.style.haveILetI false

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

open Subgroup CFSG CFSG.LocalCores
open scoped commutatorElement

variable {X : Type*} [Group X] [Finite X]

structure OuterSwap (X : Type*) [Group X] [Finite X] (J : Subgroup X) (τ : X)
    (K : Subgroup X) : Prop where
  comp : IsComponent K
  comp' : IsComponent (PartA.cj τ K)
  ne : PartA.cj τ K ≠ K
  layer_eq : layer X = K ⊔ PartA.cj τ K
  commute : ∀ a ∈ K, ∀ b ∈ PartA.cj τ K, a * b = b * a
  alt8 : Nonempty (↥K ≃* alternatingGroup (Fin 8))
  diag : ∀ x : X, x ∈ J ↔ ∃ k ∈ K, x = k * (τ * k * τ⁻¹)

variable {J : Subgroup X} {τ : X}

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
