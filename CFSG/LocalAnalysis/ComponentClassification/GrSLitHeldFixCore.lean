module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitLocalBalanceTypes
public import CFSG.Sporadic.SuzOddCore.CompQuot
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Walter.AStar.Subnormal

public section

namespace CFSG.ComponentClassification.GrSLit.HeldFix

open CFSG Subgroup

variable {X : Type*} [Group X] [Finite X]

theorem pPrimeCore_eq_bot_of_isPComponent (hO : pPrimeCore 2 X = ⊥) {L : Subgroup X}
    (hL : IsPComponent 2 L) : pPrimeCore 2 L = ⊥ := by
  obtain ⟨-, -, hs, -⟩ := hL
  exact HarrisLit.pPrimeCore_eq_bot_of_isSubnormal hO hs

theorem fusionZStar_eq_center_of_isPComponent (hO : pPrimeCore 2 X = ⊥) {L : Subgroup X}
    (hL : IsPComponent 2 L) : Open.fusionZStar L = center L :=
  HarrisLit.N36.fusionZStar_eq_center (pPrimeCore_eq_bot_of_isPComponent hO hL)

end CFSG.ComponentClassification.GrSLit.HeldFix
