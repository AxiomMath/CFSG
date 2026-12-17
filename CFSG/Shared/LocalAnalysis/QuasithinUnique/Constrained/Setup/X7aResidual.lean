module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7aResidual

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A
open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K]

public theorem isPSL_projectiveSL (hK : Nat.card K = 4) : IsPSL 3 2 2 (projectiveSL 3 K) :=
  ⟨⟨Nat.prime_two, by norm_num, by norm_num, by decide, by decide⟩, K, inferInstance,
    inferInstance, by rw [hK]; norm_num,
    ⟨(CFSG.QuasithinUnique.Setup.X7a.statedSLEquivProjectiveSL 3 K).symm⟩⟩

end CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A
