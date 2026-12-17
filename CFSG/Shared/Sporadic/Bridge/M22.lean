module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Sporadic.Bridge.M22

namespace CFSG.LocalAnalysis.GLTheoremA.T1428

public theorem card_group_M22 :
    Nat.card (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.M22).Group = 443520 := by
  obtain ⟨-, hle⟩ := CFSG.Sporadic.Bridge.M22.tauCeti_finite_card_le
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
  exact le_antisymm hle
    (CFSG.Sporadic.Bridge.M22.le_card_native.trans_eq (Nat.card_congr e.toEquiv))

end CFSG.LocalAnalysis.GLTheoremA.T1428
