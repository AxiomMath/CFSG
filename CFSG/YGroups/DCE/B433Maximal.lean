module

public import CFSG.YGroups.Y433.Bound
public import CFSG.YGroups.DCE.B433MaximalInputs

public section

namespace CFSG.YGroups.DCE.B433

open CFSG.YGroups.DCE.B433Native

theorem b433Vals_sum : ∑ l ∈ Finset.range 23, b433Vals[l]! = 1015970529280000 := by decide

end CFSG.YGroups.DCE.B433
