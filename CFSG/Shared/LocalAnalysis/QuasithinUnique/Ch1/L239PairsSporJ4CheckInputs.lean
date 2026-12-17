module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239PairsSporJ4CheckInputs
public import CFSG.Sporadic.J4.QTMask

namespace CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs
open CFSG.Sporadic.J4.QT

public theorem star_perm_facts :
    ∀ k < 3, (starPermOf k).length = 24 ∧ (∀ i < 24, (starPermOf k).getD i 0 < 24) ∧
          ∀ i < 24, ∀ c ∈ starMasks.getD i [],
            act ((k : ℤ) + 1) c ∈ starMasks.getD ((starPermOf k).getD i 0) [] := by
  decide +kernel

end CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs
