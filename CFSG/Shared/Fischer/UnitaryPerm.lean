module

public import CFSG.Fischer.UnitaryPerm
public import CFSG.Fischer.UnitaryTransport

namespace CFSG.Sporadic.Fi22
open CFSG.Blueprint.Fischer
open CFSG.Fischer
open Matrix

public theorem ψGL_tv_mulVec (w : W) (hw : hermStd w w = 0) (x : Blueprint.Fischer.V) :
    ((ψGL (tvGL w hw) : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K).mulVec x =
      x + hermitian 1 x (ψV w) • ψV w := by
  obtain ⟨x0, rfl⟩ := ψV_surjective x
  rw [ψGL_val, tvGL_val, mulVec_ψ, tvM_mulVec, ψV_add_smul, hermitian_ψ, herm_eq_std]

end CFSG.Sporadic.Fi22
