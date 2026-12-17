module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S22c
import CFSG.Quasithin.EmptyFaithful.S146zXGIdent

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P2251f

public theorem nonempty_mulEquiv_alt_five {X : Type} [Group X] (h : IsL2Ev X 2) :
    Nonempty (X ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := h
  have := Fintype.ofFinite F
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card F = Fintype.card (GaloisField 2 2) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hF, GaloisField.card 2 2 two_ne_zero]
  obtain ⟨e₂⟩ := CFSG.Quasithin.S146zX.nonempty_mulEquiv_sl_two_four_of_alt_five
  exact ⟨(e.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 2 F).symm).trans
    ((CFSG.GorensteinWalter.FieldTransport.specialLinearGroupMulEquiv
      (FiniteField.ringEquivOfCardEq hcard)).trans e₂)⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.P2251f
