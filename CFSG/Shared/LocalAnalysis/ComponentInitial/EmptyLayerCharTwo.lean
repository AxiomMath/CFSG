module

public import CFSG.Foundations.Basic
import CFSG.LocalAnalysis.ComponentInitial.EmptyLayerCharTwo
import CFSG.LocalAnalysis.ComponentInitial.SolvableCoreComponents

namespace CFSG.GH74.E2

public theorem isPComponent_two_of_component {X : Type*} [Group X] [Finite X] {K : Subgroup X}
    (hK : CFSG.IsComponent K) : CFSG.IsPComponent 2 K :=
  (CFSG.LocalAnalysis.ComponentInitial.solvable_prime_core_ordinary_components (H := X) 2
    Nat.prime_two isSolvable_pPrimeCore_two).1 K hK

end CFSG.GH74.E2
