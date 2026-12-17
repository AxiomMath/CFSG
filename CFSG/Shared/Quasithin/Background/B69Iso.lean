module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Quasithin.Background.B69Iso

namespace CFSG.Quasithin.H13.A5

public theorem false_of_isPSL_three_four_of_isPSL_four_two {X : Type} [Group X] (h3 : IsPSL 3 2 2 X)
    (h4 : IsPSL 4 2 1 X) : False := by
  obtain ⟨-, K3, _, _, hK3, ⟨e3⟩⟩ := h3
  obtain ⟨-, K4, _, _, hK4, ⟨e4⟩⟩ := h4
  exact B69.not_equiv_sl_four_psl_three (K := K4) (F := K3) (by rw [hK4]; norm_num)
    (by rw [hK3]; norm_num) e4 e3

end CFSG.Quasithin.H13.A5
