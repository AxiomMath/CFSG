module

public import CFSG.Foundations.Basic
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.LocalAnalysis.ComponentInitial.SolvableCoreComponents

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

public theorem subsec_isPComponent_two {X : Type} [Group X] [Finite X] {L : Subgroup X}
    (hL : IsComponent L) : IsPComponent 2 L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine CFSG.LocalAnalysis.ComponentInitial.isPComponent_of_isComponent_of_not_le 2 hL ?_
  have hodd : Odd (Nat.card ↥(pPrimeCore 2 X)) :=
    Nat.coprime_two_left.1 (pPrimeCore_coprime_card (p := 2) (G := X))
  exact CFSG.LocalAnalysis.ComponentInitial.not_le_of_isComponent_of_isSolvable hL
    (CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd)

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
