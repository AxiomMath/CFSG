module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Adapters.LinearSmallCatalog

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp

public theorem isPSL_two_two_two_of_isPSL_two_five {X : Type} [Group X]
    (h : IsPSL 2 5 1 X) : IsPSL 2 2 2 X := by
  obtain ⟨-, K, hKf, hKfin, hK, ⟨eX⟩⟩ := h
  obtain ⟨e5⟩ :=
    CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five K
      (Or.inr (hK.trans (by norm_num)))
  have hK2 : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
  have hK4 : Nat.card (GaloisField 2 2) = 4 := hK2.trans (by norm_num)
  obtain ⟨e'⟩ :=
    CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five (GaloisField 2 2)
      (Or.inl hK4)
  refine ⟨⟨Nat.prime_two, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  exact ⟨GaloisField 2 2, inferInstance, inferInstance, hK2, ⟨(eX.trans e5).trans e'.symm⟩⟩

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp
