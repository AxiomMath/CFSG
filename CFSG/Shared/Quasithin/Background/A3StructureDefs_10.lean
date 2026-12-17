module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Timmesfeld.Orders.Exceptional

namespace CFSG.Quasithin.T1521SCut

public theorem card_isThreeD4
    {X : Type} [Group X] (h : Is3D4 2 1 X) : Nat.card X = 211341312 := by
  have h1 := CFSG.Timmesfeld.card_chevalleyExceptionalModel_two h
  norm_num [CFSG.Open.ordTrialityD4] at h1
  exact h1

end CFSG.Quasithin.T1521SCut
