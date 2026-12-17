module

public import CFSG.LocalAnalysis.StandardType.GGSixTCWP5Model
public import CFSG.LocalAnalysis.StandardType.GGSixTCWP4Lower

import CFSG.LocalAnalysis.StandardType.GGNbrInnerWeylTwE6Lift

public section

namespace CFSG.StandardType.TableCRes

open CFSG.Assembly CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.StandardType CFSG.Open

section Lower

variable {X : Type} [Group X] [Finite X] {n f p : ℕ} {G₀ B D J L : Subgroup X} {x : X}

theorem lower_twE6_two
    {ψ : (ggU .twistedE6 n f).K →* X} (h : GGTCHyp .twistedE6 n f ψ p G₀ B D J L x)
    (hc : orderOf ((2 : ZMod p) ^ f) = 2) (hp : p ≠ 3) : p ^ 5 ≤ Nat.card B := by
  have hf : 1 ≤ f := h.adm.2.1
  obtain ⟨K, hF, hfin, hK, ⟨θ⟩⟩ := h.exists_twE6_recipe_equiv
  have hpq : p ∣ 2 ^ f + 1 := dvd_two_pow_add_one h.prime hc
  have hT : GGTorusLift p (TwE6Delta.liftRank p) (TwE6Delta.RecipeR K f) :=
    ggTorusLift_twE6Add_holds hf hK h.prime hpq
  have h5 := h.pow_le_card_of_torusLift θ hT
  rwa [TwE6Delta.liftRank_of_ne hp] at h5

end Lower

end CFSG.StandardType.TableCRes

end
