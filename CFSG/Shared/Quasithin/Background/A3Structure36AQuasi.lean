module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Quasithin.Background.A3Structure36AQuasi
import CFSG.Quasithin.Background.A3Structure37Base

namespace CFSG.Quasithin.SBc13

public theorem card_center_of_quasisimple {X : Type} [Group X] (hq : CFSG.IsQuasisimple X)
    (h : A36Common X) :
    Nat.card (Subgroup.center X) = 1 ∨ Nat.card (Subgroup.center X) = 3 := by
  have hF : CFSG.fittingSubgroup X ≤ Subgroup.center X := A37.fitting_le_center hq h
  obtain ⟨-, -, halt, -, -⟩ := h
  rcases halt with ⟨hgf, -⟩ | ⟨hFZ, -, hcard⟩
  · exact absurd hgf (A36A.generalizedFitting_ne_fittingSubgroup hq hF)
  · rw [← hFZ]
    exact hcard

end CFSG.Quasithin.SBc13
