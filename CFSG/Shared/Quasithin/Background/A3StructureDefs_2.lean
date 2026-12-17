module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.LieType.Simplicity.Classical
import CFSG.LieType.Simplicity.Suzuki

namespace CFSG.Quasithin.E2

public theorem isSimpleGroup_of_psl_or_sz {Y : Type} [Group Y] {n : ℕ}
    (h : IsPSL 2 2 n Y ∨ IsSz n Y) : IsSimpleGroup Y := by
  rcases h with h | h
  · exact (CFSG.LieType.Simplicity.fam_PSL_simplicity Y 2 2 n h).2
  · exact (CFSG.LieType.Simplicity.fam_2b2_simplicity Y 2 n h).2

end CFSG.Quasithin.E2
