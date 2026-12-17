module

public import CFSG.HardMathSupport.Timmesfeld.Balance.Basic
import CFSG.HardMathSupport.Timmesfeld.Proving.MapGLAPPrimeCore

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG
open CFSG.HardMathSupport.Timmesfeld.Balance
open scoped commutatorElement

public theorem h1Stmt_zero : H1Stmt.{0} := by
  intro X Z _ _ _ φ hφ p hp Q hQ
  exact CFSG.HardMathSupport.Timmesfeld.Proving.map_glaPPrimeCoreOf_centralizer_le φ hφ hp hQ

end CFSG.HardMathSupport.Solomon.Coordinator
