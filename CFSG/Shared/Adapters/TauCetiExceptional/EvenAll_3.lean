module

public import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.Adapters.TauCetiExceptional.B1Exceptional

namespace CFSG.HardMathSupport.Dickson.I271.B3BLeaf

public theorem untwistedModel_of_all {τ : CFSG.Blueprint.Chevalley.Tag}
    {c : TauCeti.PrimePower → TauCeti.LieTypeIndex}
    (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c) (q : TauCeti.PrimePower)
    (hv : (c q).Valid) {S : Type} [Group S]
    (e : S ≃* TauCeti.ValidLieTypeIndex.Group ⟨c q, hv⟩) :
    CFSG.Blueprint.UntwistedChevalleyModel S τ (q.p ^ q.exponent) := by
  have hK := CFSG.TauCetiBridge.card_fieldOf q Nat.one_pos
  rw [pow_one] at hK
  obtain ⟨φ⟩ := hB q hv (CFSG.TauCetiBridge.fieldOf q 1) hK
  exact ⟨CFSG.TauCetiBridge.fieldOf q 1, inferInstance, inferInstance, hK.trans q.card_def,
    ⟨e.trans φ.symm⟩⟩

end CFSG.HardMathSupport.Dickson.I271.B3BLeaf
