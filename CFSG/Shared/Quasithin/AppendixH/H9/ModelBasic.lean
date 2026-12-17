module

public import CFSG.Quasithin.AppendixH.H9.H93.ExplicitDefs
public import CFSG.Quasithin.AppendixH.H9.ModelBasic

namespace CFSG.ASVolI.ChH
open scoped Matrix

public theorem pairActN_invGL4_pairVec (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h : A * A = 1)
    (hT : Aᵀ = A) (a b : Fin 4 → ZMod 2) :
    pairActN 4 (invGL4 A h) (pairVec a b) = pairVec (A *ᵥ a) (A *ᵥ b) := by
  have hd : ((dualGLn 4 (invGL4 A h) : GL (Fin 4) (ZMod 2)) :
      Matrix (Fin 4) (Fin 4) (ZMod 2)) = A := by
    rw [dualGLn_val]
    exact hT
  rw [pairActN_pairVec, hd]
  rfl

end CFSG.ASVolI.ChH

namespace CFSG.ASVolI.ChH.A1FixedPoints

public theorem pairActN_gZJ_pairVec (a b : Fin 4 → ZMod 2) :
    pairActN 4 gZJ (pairVec a b) = pairVec (vZJ a) (vZJ b) := by
  refine (pairActN_pairVec gZJ a b).trans ?_
  have h1 : ((gZJ : GL (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) = mZJ := rfl
  have h2 : ((dualGLn 4 gZJ : GL (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) = mZJ :=
    (dualGLn_val gZJ).trans mZJ_transpose
  rw [h1, h2, mZJ_mulVec, mZJ_mulVec]

end CFSG.ASVolI.ChH.A1FixedPoints
