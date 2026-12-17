module

public import CFSG.Quasithin.Recognition.Stroth.BenderH7
import CFSG.Quasithin.Recognition.Stroth.F112Tree

namespace CFSG.Quasithin.Stroth.Rq
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {L1 : Subgroup G} {L2 : Subgroup G} {S : Subgroup G}

public theorem Q2_le_S (hF : F112HypW L1 L2 S) : Q2 L1 L2 S ≤ S :=
  F7.isSylowTwoOf_pCoreOf_le (f112_isSylowTwoOf_P2 hF)

end CFSG.Quasithin.Stroth.Rq
