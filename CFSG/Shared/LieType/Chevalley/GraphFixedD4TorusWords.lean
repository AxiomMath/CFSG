module

public import CFSG.LieType.Steinberg.Isogeny.E6
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation
import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
import CFSG.LieType.Steinberg.Isogeny.TwistedE6

namespace CFSG.StandardType.InnerDiagTwE6
open CFSG.LieType.Steinberg
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Isogeny
open CFSG.LieType.Steinberg.Minuscule
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {k : Type} [Field k] [Finite k]

public theorem e6Isogeny_hm (a : Fin (Tag.rank .E6)) (s : kˣ) :
    ((e6Isogeny k (e6Data_valid.hm k a s) : ↥(adjointGroup .E6 k)) : ModGL .E6 k) =
      rootDiagUnit .E6 (fun j => s ^ Tag.cartan .E6 a j) := by
  rw [← torusElt_eq_rootDiagUnit]
  change ((e6Isogeny k (e6Data_valid.nt k a s * (e6Data_valid.nt k a 1)⁻¹) :
    ↥(adjointGroup .E6 k)) : ModGL .E6 k) = _
  rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, HardMathSupport.Cooperstein.Coordinator.CurtisTw.e6Isogeny_nt, HardMathSupport.Cooperstein.Coordinator.CurtisTw.e6Isogeny_nt,
    weylElt_inv]
  rfl

end CFSG.StandardType.InnerDiagTwE6
