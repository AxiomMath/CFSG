module

public import CFSG.Assembly.GL83LieDefs
import CFSG.Adapters.ProjectiveSpecialLinear

namespace CFSG.Quasithin.SqModel
open CFSG.Assembly.LowTwoRank
open scoped Matrix
variable {K : Type} [Field K]

public theorem nonempty_statedProj_mulEquiv_sl [CharP K 2] :
    Nonempty (StatedProj (StatedSL 2 K) ≃* Matrix.SpecialLinearGroup (Fin 2) K) :=
  ⟨((QuotientGroup.quotientMulEquivOfEq (Open.StatedAPI.statedScalars_subgroupOf_statedSL_two_eq_bot (K := K))).trans
    QuotientGroup.quotientBot).trans (specialLinearGroupEquivStatedSL 2 K).symm⟩

end CFSG.Quasithin.SqModel
