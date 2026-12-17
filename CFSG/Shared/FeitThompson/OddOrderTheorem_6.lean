module

public import CFSG.HardMathSupport.Solomon.LocalBalance.TwoSubgroup
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem inputFT : InputFeitThompson := fun _ _ _ h => CFSG.FeitThompson.isSolvable_of_odd_natCard _ h

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
