module

public import CFSG.LieType.Chevalley.C2E6StandardFixedData
public import CFSG.LieType.Chevalley.E6GraphLeviRealization

namespace CFSG.StandardType.TwE6MaxEleven
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Chevalley.C2E6Std
open CFSG.LieType.Chevalley.C2E6Overlap

public theorem levi_setA_eq :
    (C2E6Std.setA : Set (Fin TwistTag.E6.tag.rank)) = E6GraphLevi.setA := by
  ext i
  show i ∈ ({0, 2, 3, 4, 5} : Set (Fin 6)) ↔ i ∈ {j : Fin 6 | j ≠ 1}
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  revert i
  decide

end CFSG.StandardType.TwE6MaxEleven
