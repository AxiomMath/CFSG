module

public import CFSG.ClassicalInvolution.Q3.Q3ZAdjSp
public import CFSG.ClassicalInvolution.WeakCT.Sides
public import CFSG.ClassicalInvolution.WeakCT.SpModel
import CFSG.ClassicalInvolution.Q3.Q3WChain
import CFSG.ClassicalInvolution.Q3.Q3ZAdjMain
import CFSG.ClassicalInvolution.WeakCT.Main
import CFSG.ClassicalInvolution.WeakCT.SpPair
import CFSG.ClassicalInvolution.WeakCT.TwistedE6Basic
import CFSG.ClassicalInvolution.WeakCT.TwistedTransport
import CFSG.Mathlib.Algebra.Group.Subgroup.Ker
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.ClassicalInvolution.Q3.Q3V
open CFSG.ClassicalInvolution.Models.SymplecticPairs
open CFSG.ClassicalInvolution.Q3.Q3Z
open CFSG.ClassicalInvolution.WeakCT (blk blockSL spBlock LinearBlockStandardPair spBlock_one_eq_longBlock spBlock_zero_eq_shortBlock map_blk)
open scoped MatrixGroups
variable {K : Type} {K' : Type} [Field K] [Field K'] {n : ℕ}

public theorem spMap_comp_spBlock_one (φ : K →+* K') :
    (spMap (n := 2) φ).comp (spBlock K 1) =
      (spBlock K' 1).comp (Matrix.SpecialLinearGroup.map φ : SL(2, K) →* SL(2, K')) := by
  rw [spBlock_one_eq_longBlock, spBlock_one_eq_longBlock]
  exact MonoidHom.ext fun A => spMap_longBlock φ 1 A

end CFSG.ClassicalInvolution.Q3.Q3V

namespace CFSG.ClassicalInvolution.Q3.Q3V
open CFSG.ClassicalInvolution.Models.SymplecticPairs
open CFSG.ClassicalInvolution.Q3.Q3Z
open CFSG.ClassicalInvolution.WeakCT (blk blockSL spBlock LinearBlockStandardPair spBlock_one_eq_longBlock spBlock_zero_eq_shortBlock map_blk)
open scoped MatrixGroups
variable {K : Type} {K' : Type} [Field K] [Field K'] {n : ℕ}

public theorem spMap_comp_spBlock_zero (φ : K →+* K') :
    (spMap (n := 2) φ).comp (spBlock K 0) =
      (spBlock K' 0).comp (Matrix.SpecialLinearGroup.map φ : SL(2, K) →* SL(2, K')) := by
  rw [spBlock_zero_eq_shortBlock, spBlock_zero_eq_shortBlock]
  exact MonoidHom.ext fun A => spMap_shortBlock φ zero_ne_one A

end CFSG.ClassicalInvolution.Q3.Q3V

namespace CFSG.ClassicalInvolution.Q3.Q3V
open CFSG.ClassicalInvolution.WeakCT (blk blockSL spBlock LinearBlockStandardPair spBlock_one_eq_longBlock spBlock_zero_eq_shortBlock map_blk)
open scoped MatrixGroups
variable {K : Type} {K' : Type} [Field K] [Field K']

public theorem map_comp_blk (φ : K →+* K') (s : Fin 2) :
    (Matrix.SpecialLinearGroup.map φ : SL(3, K) →* SL(3, K')).comp (blk K s) =
      (blk K' s).comp (Matrix.SpecialLinearGroup.map φ : SL(2, K) →* SL(2, K')) :=
  MonoidHom.ext fun A => map_blk φ s A

end CFSG.ClassicalInvolution.Q3.Q3V
