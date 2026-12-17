module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.LieType.BorelTits.Basic

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.QuasithinUnique
open CFSG.LieType.BorelTits
universe u
variable {G : Type u} [Group G] [Finite G] {H : Subgroup G} {T : Subgroup G}

public theorem pCoreOf_le_of_isSylowTwoOf (hT : IsSylowTwoOf T H) : pCoreOf 2 H ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T' : Sylow 2 H :=
    (hT.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hT.1).symm).toSylow hT.2.2
  have hn : (pCore 2 H).Normal := pCore_normal 2
  have hle : pCore 2 H ≤ (T' : Subgroup H) := (pCore_isPGroup 2).le_sylow_of_normal T'
  rintro _ ⟨y, hy, rfl⟩
  have := hle hy
  simp only [T', IsPGroup.toSylow_coe] at this
  exact Subgroup.mem_subgroupOf.1 this

end CFSG.Quasithin
