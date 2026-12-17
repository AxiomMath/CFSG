module

public import CFSG.CharacterTheory.Blocks.Defs
public import CFSG.CharacterTheory.TwoRankLowerBound.CharacterBasis
import CFSG.CharacterTheory.Blocks.CharacterCriterion
import CFSG.CharacterTheory.TwoRankLowerBound.NormalComplementBlock

namespace CFSG.Walter.WardLocal
open scoped BigOperators Classical Pointwise
open CFSG.TwoRankLowerBound.Helpers

public theorem mem_range_basis {S : Type} [Group S] [Fintype S]
    (basis : FiniteIrreducibleCharacterBasis S) {χ : S → ℂ} (hχ : χ ∈ BlocksIrr S) :
    ∃ label, (basis.representation label).character = χ := by
  rw [blocksIrr_eq_irreducible_characters] at hχ
  obtain ⟨data, hirr, rfl⟩ := hχ
  exact finiteIrreducibleCharacterBasis_contains_irreducible basis data hirr

end CFSG.Walter.WardLocal
