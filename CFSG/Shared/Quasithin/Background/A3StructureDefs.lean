module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Adapters.StatedPSLTwo

namespace CFSG.Quasithin.A313
open Matrix

public theorem isPSL_two_of_mulEquiv {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {Y : Type} [Group Y]
    (e : Y ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod r)) : IsPSL 2 r 1 Y :=
  CFSG.Open.StatedAPI.statedClassicalModel_psl_two_of_mulEquiv_zmod hr h5 e

end CFSG.Quasithin.A313

namespace CFSG.Quasithin.C48

public theorem isSimpleGroup_psl_two {X : Type} [Group X] {p e : ℕ} (hX : IsPSL 2 p e X) :
    IsSimpleGroup X :=
  CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel_psl_two hX

end CFSG.Quasithin.C48
