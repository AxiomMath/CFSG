module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
import CFSG.LocalAnalysis.PreuniquenessRankFour.GeneratorRank

namespace CFSG.LocalAnalysis.SymplecticFourRankThompson
open CFSG.PreuniquenessRankFour.Helpers

public theorem card_frattini_quotient_eq {X : Type*} [Group X] [Finite X] (hX : IsPGroup 2 X) :
    Nat.card (X ⧸ frattini X) = 2 ^ Group.rank X := by
  let : IsMulCommutative (X ⧸ frattini X) := pGroup_frattini_quotient_isMulCommutative 2 hX
  let : CommGroup (X ⧸ frattini X) := IsMulCommutative.instCommGroup
  let := pGroup_binary_frattini_quotient_module hX
  rw [← twoGroup_frattini_finrank_eq_group_rank hX]
  exact (FiniteField.pow_finrank_eq_natCard 2 (Additive (X ⧸ frattini X))).symm

end CFSG.LocalAnalysis.SymplecticFourRankThompson
