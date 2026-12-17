module

public import CFSG.Quasithin.Background.C2Defs
import CFSG.Quasithin.Background.E1Defs

namespace CFSG.Quasithin.SmithC27
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCore_le_oTwoZIn' (L : Subgroup G) : pCoreOf 2 L ≤ oTwoZIn L := by
  rw [C2A3Orbits.pCoreOf_eq_map_pCore]
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, Subgroup.mem_comap.2 ?_, rfl⟩
  have : (QuotientGroup.mk' (CFSG.pCore 2 ↥L)) y = 1 := (QuotientGroup.eq_one_iff y).2 hy
  rw [this]
  exact Subgroup.one_mem _

end CFSG.Quasithin.SmithC27
