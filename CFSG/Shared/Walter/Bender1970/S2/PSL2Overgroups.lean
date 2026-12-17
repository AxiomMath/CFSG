module

public import CFSG.Open.StatedDefs
import CFSG.Adapters.RankTwoModelTransports
import CFSG.Walter.Bender1970.S2.PSL2Overgroups

namespace CFSG.Quasithin.H13.Ch837
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem statedClassicalModel_psl25_of_psl24 {Q : Type} [Group Q]
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel Q .PSL 2 2 2) :
    CFSG.Assembly.LowTwoRank.StatedClassicalModel Q .PSL 2 5 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨e4⟩ := CFSG.Adapters.RankTwoModelTransports.nonempty_mulEquiv_psl_galoisField _ 2 2 2 h
  obtain ⟨e54⟩ := CFSG.Walter.nonempty_psl2_five_mulEquiv_psl2_four
  exact CFSG.Assembly.LowTwoRank.statedClassicalModel_psl_two_of_mulEquiv Q 5 1 (by norm_num)
    (e4.trans e54.symm)

end CFSG.Quasithin.H13.Ch837
