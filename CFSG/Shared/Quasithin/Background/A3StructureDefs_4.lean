module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Open.StatedZModTwo

namespace CFSG.Quasithin.R3c2
open CFSG.Quasithin
open CFSG.Quasithin.Vol2
open CFSG.Assembly.LowTwoRank

public theorem isPSL_two_of_statedSL {n : ℕ} (hn : 3 ≤ n) {X : Type} [Group X]
    (e : X ≃* ↥(StatedSL n (ZMod 2))) : IsPSL n 2 1 X :=
  CFSG.Open.StatedAPI.statedClassicalModel_psl_of_mulEquiv_statedSL_zmod_two hn e

end CFSG.Quasithin.R3c2
