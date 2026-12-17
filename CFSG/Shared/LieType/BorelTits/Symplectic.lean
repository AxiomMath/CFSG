module

public import CFSG.LieType.BorelTits.Symplectic
public import CFSG.LocalAnalysis.ComponentInitial.LinearPairedSymplectic

namespace CFSG.Quasithin.LieOver
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.BorelTits

public theorem ld_spForm_β {r : ℕ} {K : Type} [Field K] (u v : Fin r ⊕ Fin r → K) :
    (spForm r K).β u v = pairedSympForm K r u v :=
  (Matrix.toBilin'_apply' _ u v).symm

end CFSG.Quasithin.LieOver
