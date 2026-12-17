module

public import CFSG.Quasithin.Background.B6Defs
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.Quasithin.Background.B6Basic

namespace CFSG.AGLEmbeddingD2.Tits.GN516
open CFSG.Open
open CFSG.Quasithin
open CFSG.QuasithinUnique

public theorem isSolvable_kerIn {G : Type} [Group G] [Finite G] {H R M : Subgroup G}
    (h : MinParabolic H R M) : Group.IsSolvable ↥(kerIn M H) := by
  have hsyl := h.isSylowTwoOf_pCoreOf_kerIn
  have hQJ : pCoreOf 2 H ≤ kerIn M H := hsyl.1
  have hNn : ((pCoreOf 2 H).subgroupOf (kerIn M H)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQJ).2
      (h.kerIn_le_H.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H))
  have h2 : IsPGroup 2 ↥((pCoreOf 2 H).subgroupOf (kerIn M H)) :=
    (hsyl.2.1).of_equiv (Subgroup.subgroupOfEquivOfLe hQJ).symm
  have hnil := h2.isNilpotent
  have : Group.IsSolvable ↥((pCoreOf 2 H).subgroupOf (kerIn M H)) := inferInstance
  have hodd : Odd (Nat.card (↥(kerIn M H) ⧸ (pCoreOf 2 H).subgroupOf (kerIn M H))) := by
    rw [Nat.odd_iff]
    have hrel := hsyl.2.2
    rcases Nat.even_or_odd (Nat.card (↥(kerIn M H) ⧸ (pCoreOf 2 H).subgroupOf (kerIn M H)))
      with he | ho
    · exact absurd (even_iff_two_dvd.1 he) hrel
    · exact Nat.odd_iff.1 ho
  have hq : Group.IsSolvable (↥(kerIn M H) ⧸ (pCoreOf 2 H).subgroupOf (kerIn M H)) :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  exact Group.isSolvable_of_ker_le_range ((pCoreOf 2 H).subgroupOf (kerIn M H)).subtype
    (QuotientGroup.mk' ((pCoreOf 2 H).subgroupOf (kerIn M H))) (by simp)

end CFSG.AGLEmbeddingD2.Tits.GN516
