module

public import CFSG.CharacterTheory.Blocks.Defs
public import CFSG.CharacterTheory.TwoRankLowerBound.CharacterBasis
import CFSG.CharacterTheory.Blocks.CharacterCriterion

namespace CFSG.Semidihedral.Principal.GL2Columns
open CFSG.TwoRankLowerBound.Helpers

public theorem label_mem_blocksIrr {G : Type} [Group G] [Fintype G]
    (basis : FiniteIrreducibleCharacterBasis G) (l : basis.index) :
    (basis.representation l).character ∈ CFSG.BlocksIrr G := by
  rw [CFSG.blocksIrr_eq_irreducible_characters]
  exact ⟨basis.representation l, basis.irreducible l, rfl⟩

end CFSG.Semidihedral.Principal.GL2Columns
