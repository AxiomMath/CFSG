module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K]

public theorem isSylowTwoOf_projU [CharP K 2] :
    QuasithinUnique.IsSylowTwoOf (projUnitriangular 3 K) ⊤ := by
  obtain ⟨P, hP⟩ := exists_sylow_projUnitriangular (K := K) 2 (n := 3) (by norm_num)
  exact hP ▸ H13.L32A.C.SkPf.isSylowTwoOf_sylow P

end CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A
