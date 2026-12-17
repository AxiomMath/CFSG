module

public import CFSG.HardMathSupport.Timmesfeld.RootAut.Orbit
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import CFSG.HardMathSupport.Timmesfeld.RootAut.Count
import CFSG.RankThree.PartTwo.Census.Spin.CarrierD

namespace CFSG.LocalAnalysis.GLTheoremA.I167
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.HardMathSupport.Timmesfeld
open CFSG.HardMathSupport.Timmesfeld.RootAut
open TauCeti

public theorem exc_component_shape_aux2 (t : DynkinType) (ht : t.Valid) (i : Fin t.rank)
    (j : Fin t.numRoots) :
    coordReflect t.cartanMatrix i ((t.simplyConnectedRootDatum ht).coroot j) =
      (t.simplyConnectedRootDatum ht).coroot
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) j) := by
  rw [coordReflect, ← DynkinType.coroot_simpleIndex t ht i,
    ← exc_component_shape_aux1 t ht i j,
    ← RootPairing.reflectionPerm_coroot]

end CFSG.LocalAnalysis.GLTheoremA.I167
