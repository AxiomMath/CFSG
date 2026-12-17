module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Sporadic.Schreier.TitsStab
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X6TitsLatticeCoreBase

namespace CFSG.QuasithinUnique.Setup.X6.TitsLat
open CFSG.Sporadic.Schreier.Tits
open CFSG.QuasithinUnique.Setup.X6.TitsLat
open scoped Pointwise

public theorem isSylowTwoOf_flagStab
    : CFSG.QuasithinUnique.IsSylowTwoOf titsFlagStab ⊤ := by
  have h8 : Nat.card titsFlagStab = 2 ^ 11 := by rw [card_titsFlagStab]; norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨le_top, IsPGroup.of_card h8, ?_⟩
  rw [show (titsFlagStab.subgroupOf ⊤).index = titsFlagStab.index from
    Subgroup.relIndex_top_right titsFlagStab, titsFlagStab_index]
  decide

end CFSG.QuasithinUnique.Setup.X6.TitsLat
