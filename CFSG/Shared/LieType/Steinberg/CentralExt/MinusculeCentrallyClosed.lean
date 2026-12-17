module

public import CFSG.LieType.Steinberg.CentralExt.MinusculeCentrallyClosed
public import CFSG.LieType.Steinberg.TwistedE6.Weyl

namespace CFSG.StandardType.KG82
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.Minuscule
open CFSG.LieType.Steinberg.TwistedE6
open CFSG.LieType.Steinberg.CentralExt.MinusculeClosed
variable {k : Type} [Field k]

public theorem torusHom_eq_minTorus :
    torusHom k = minTorus e6Data_valid k :=
  rfl

end CFSG.StandardType.KG82
