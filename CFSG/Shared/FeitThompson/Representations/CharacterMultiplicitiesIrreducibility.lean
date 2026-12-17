module

public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms
import CFSG.FeitThompson.Representations.CharacterMultiplicitiesIrreducibility

namespace CFSG.FeitThompson.InducedCharacterConstruction

open CFSG.FeitThompson in
public theorem fdRepCharacter_mem_span_Irr {H : Type*} [Group H] [Finite H] (W : FDRep ℂ H) :
    FDRep.character W ∈ Submodule.span ℤ (Irr H) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨m, hm⟩ := exists_character_eq_sum_nsmul (show Representation ℂ H W.V from W.ρ)
  rw [show FDRep.character W = (show Representation ℂ H W.V from W.ρ).character from rfl, hm]
  refine Submodule.sum_mem _ fun ψ _ => ?_
  rw [Nat.cast_smul_eq_nsmul ℂ]
  exact nsmul_mem (Submodule.subset_span (mem_irrFinset.1 ψ.2)) _

end CFSG.FeitThompson.InducedCharacterConstruction
