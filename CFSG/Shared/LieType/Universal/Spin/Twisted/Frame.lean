module

public import CFSG.ClassicalGroups.Orthogonal.Eichler
public import CFSG.LieType.Universal.Spin.Twisted.Frame

namespace CFSG.ClassicalInvolution.ModelFacts.OrthAut
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin
open CFSG.LieType.Universal.Spin.Twisted
open scoped Matrix MatrixGroups
variable {F : Type} [Field F] {n : ℕ} {b : F} {c : F} (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0)

public theorem spinAction_twShortRoot_eq_eichler (i : Fin (n - 1)) (s : Bool) (p : Fin 2 → F) :
    spinAction (quadMinus n F b c) (twShortRoot n hirr i s (.ofAdd p)) =
      eichler (quadMinus n F b c) (minusVec n i s) (planeVec n p) := by
  refine LinearEquiv.ext fun v => ?_
  rw [spinAction_twShortRoot, eichler_apply (quadMinus_minusVec n b c i s)
    (polar_minusVec_planeVec n b c i s p), quadMinus_planeVec']
  module

end CFSG.ClassicalInvolution.ModelFacts.OrthAut
