module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Timmesfeld.Final.PSU33

namespace CFSG.Quasithin.SBc17

public theorem nonempty_mulEquiv_PSU3_of_isPSU {X : Type} [Group X] (h : IsPSU 3 3 1 X) :
    Nonempty (X ≃* CFSG.Open.PSU3 3 1) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (GaloisField 3 (2 * 1))
  have hc : Fintype.card K = Fintype.card (GaloisField 3 (2 * 1)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
      CFSG.Timmesfeld.Final.GF9.card]
  obtain ⟨e'⟩ := CFSG.Timmesfeld.Final.nonempty_statedProj_statedSU_equiv_PSU3
  exact ⟨e.trans ((CFSG.Fischer.Classification.Recognition.statedProjSUEquiv
    (FiniteField.ringEquivOfCardEq hc) 3 (3 ^ 1)).trans e')⟩

end CFSG.Quasithin.SBc17
