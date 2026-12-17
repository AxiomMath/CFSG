module

public import CFSG.GH74.GLS.IVK.Defs2
public import CFSG.GH74.GLS.IVK.Lifted.SL2Aut

namespace CFSG.GH74.GLS.IVK.Prod3
open Subgroup
open CFSG
open CFSG.Assembly.LowTwoRank
open Matrix
open CFSG.GH74.GLS.IVK.Lifted (slFieldAut)

public theorem stableAut_eq_slFieldAut {F : Type} [Field F] [Finite F] (σ : F ≃+* F) (g : SpecialLinearGroup (Fin 2) F) :
    stableAut (StatedSL 2 F) (fieldStable_statedSL 2) σ (specialLinearGroupEquivStatedSL 2 F g) =
      specialLinearGroupEquivStatedSL 2 F (slFieldAut σ g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

end CFSG.GH74.GLS.IVK.Prod3
