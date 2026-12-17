module

public import CFSG.Blueprint.Chevalley
public import CFSG.LieType.RootSystem.Basic

namespace CFSG.LieType.Steinberg.Minuscule
open CFSG.Blueprint.Chevalley
open CFSG.LieType.RootSystem
open scoped commutatorElement
variable {τ : Tag}

public theorem weylAction_simple_apply (hA : TauCeti.IsFiniteType τ.cartan) (i : Fin τ.rank)
    (γ : Fin τ.rank → ℤ) :
    weylAction hA ((coxeterMatrix hA).toCoxeterSystem.simple i) γ = reflect τ i γ := by
  rw [weylAction_simple, reflection_apply]
  rfl

end CFSG.LieType.Steinberg.Minuscule
