module

public import CFSG.HardMathSupport.Timmesfeld.FieldBonus.SL2Pair
import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_TablesA

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoInAux
open scoped commutatorElement
open Matrix
open CFSG.HardMathSupport.Timmesfeld.FieldBonus.Orth
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem u1_ne_one : (u1 : SL(2, F)) ≠ 1 := by
  intro h
  have := congrArg (fun g : SL(2, F) => (g : Matrix (Fin 2) (Fin 2) F) 0 1) h
  simp [u1] at this

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoInAux
