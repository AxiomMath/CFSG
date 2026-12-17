module

public import CFSG.Sporadic.ONOddCore.OuterEmbeds
public import CFSG.Sporadic.ONOddCore.LocalAutOrders
import CFSG.Shared.Sporadic.ONOddCore.OuterEmbeds

public section

namespace CFSG.Sporadic.SteinbergBI

open CFSG.ONSchreier CFSG.Sporadic.ONOddCore CFSG.ComponentClassification.OuterAutomorphisms

theorem cti_on_outer_order_divides_four
    {T : Type*} [Group T]
    (hT : Nonempty (T ≃* Blueprint.NativeSporadic.ON)) : Nat.card (Outer T) ∣ 4 := by
  obtain ⟨e⟩ := hT
  rw [RankThree.PartOne.card_outer_eq_of_mulEquiv (e.trans onEquivPv)]
  exact card_outer_Pv_dvd_four

end CFSG.Sporadic.SteinbergBI
