module

public import CFSG.LocalAnalysis.WeakClosure81.W183TwoDyn
public import CFSG.LocalAnalysis.WeakClosure81.W183FinSp44GraphOdd
import CFSG.LocalAnalysis.WeakClosure81.W183FinA6Aux2
public import CFSG.LocalAnalysis.WeakClosure81.W183Fin2

public section

namespace CFSG.LocalAnalysis.WeakClosure81

theorem finGraphOdd_holds : FinGraphOdd := by
  intro Y _ _ L hLn h hC hτ a ha
  rcases h with h | h
  · exact w183fin_finGraphOdd_A6 Y L hLn h hC hτ a ha
  · exact finGraphOddSp44_holds Y L hLn h hC hτ a ha

end CFSG.LocalAnalysis.WeakClosure81

end
