module

public import CFSG.LieType.SeitzGeneration.ExcOuterLeOne.RootTransport
import CFSG.LieType.Ree.Duality

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem rootNorm_F4_eq {γ : Fin Tag.F4.rank → ℤ} (hγ : IsRoot Tag.F4 γ) :
    rootNorm Tag.F4 γ = 2 ∨ rootNorm Tag.F4 γ = 4 := by
  have h := CFSG.LieType.Ree.ReeTag.quadForm_eq (t := CFSG.LieType.Ree.ReeTag.F4) (α := γ) hγ
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (by decide))

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne
