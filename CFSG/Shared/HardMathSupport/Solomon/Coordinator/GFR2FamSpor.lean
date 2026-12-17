module

public import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB7QPUSporSRNum

namespace CFSG.LocalAnalysis.GLTheoremA.I1416Rows
open CFSG.ComponentClassification.GSThmB.QPUSpor (sporFactors sporOrder sporFactors_prime sporFactors_nodup exists_of_prime_pow_dvd_prod)
set_option linter.unusedSectionVars false

public theorem sporOrd_eq_sporOrder (s : TauCeti.SporadicName) :
    CFSG.HardMathSupport.Solomon.Coordinator.sporOrd s = sporOrder s := by
  cases s <;> rfl

end CFSG.LocalAnalysis.GLTheoremA.I1416Rows
