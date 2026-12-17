module

public import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldBasic
public import CFSG.RankThree.OrthogonalInvolutions.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.Rank_3

public section

namespace CFSG.RankThree.PartOne.FieldFix

open Matrix Module

section Rank

variable {F E : Type*} [Field F] [Field E] {m : Type*} [Fintype m] [DecidableEq m]

end Rank

section CommSpace

open CFSG.RankThree.PartOne.KCOrthogonalSubfield
  CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.RankThree.OrthogonalInvolutions

variable {K : Type} [Field K] (k : Subfield K) {d : ℕ}

theorem commSpace_matrixLinearEquiv {F : Type} [Field F] (A : GL (Fin d) F) :
    commSpace (matrixLinearEquiv A) = LinearMap.range (Matrix.mulVecLin (A.val - 1)) := by
  refine congrArg LinearMap.range (LinearMap.ext fun v => ?_)
  simp [matrixLinearEquiv_apply]

theorem finrank_commSpace_matrixLinearEquiv {F : Type} [Field F] (A : GL (Fin d) F) :
    finrank F (commSpace (matrixLinearEquiv A)) = (A.val - 1).rank := by
  rw [commSpace_matrixLinearEquiv]
  exact Matrix.finrank_range_mulVecLin _

theorem finrank_commSpace_glIncl (x : GL (Fin d) k) :
    finrank K (commSpace (matrixLinearEquiv (glIncl k x))) =
      finrank k (commSpace (matrixLinearEquiv x)) := by
  rw [finrank_commSpace_matrixLinearEquiv, finrank_commSpace_matrixLinearEquiv, glIncl_val,
    ← rank_map_eq k.subtype (x.val - 1),
    Matrix.map_sub (f := ⇑k.subtype) (fun a b => map_sub k.subtype a b),
    Matrix.map_one _ (map_zero _) (map_one _)]

end CommSpace

end CFSG.RankThree.PartOne.FieldFix
