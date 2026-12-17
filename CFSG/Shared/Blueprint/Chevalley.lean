module

public import CFSG.Blueprint.Chevalley
public import CFSG.ClassicalInvolution.ModelFacts.RootLength

namespace CFSG.StandardType.LieKnownR2.Short
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem isIrreducible_cartan_F4 :
    CFSG.ClassicalInvolution.ModelFacts.IsIrreducible (Tag.cartan .F4) := by
  refine CFSG.ClassicalInvolution.ModelFacts.isIrreducible_of_parent
    (0 : Fin 4) (![0, 0, 1, 2] : Fin 4 → Fin 4) (fun j => j.val) ?_
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · decide
  · decide
  · decide

end CFSG.StandardType.LieKnownR2.Short
