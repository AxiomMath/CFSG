module

public import CFSG.Quasithin.Background.RonanD35SL
public import CFSG.Quasithin.Background.RonanD35Sp4
public import CFSG.Quasithin.Background.RonanD35A6
public import CFSG.Quasithin.Background.RonanD35A7
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Quasithin.RonanD35

open CFSG.Quasithin CFSG.Open

theorem isFFModule_of_d35List {W : Type} [CommGroup W] [Finite W] (hW : ∀ w : W, w * w = 1)
    {L : Subgroup (MulAut W)} {V : Subgroup W} (hLs : L ≤ stabSub V)
    (h : (∃ n, BinaryNaturalSL L V (V ⊓ fixV L) 3 n) ∨ (∃ n, BinaryNaturalSp4 L V (V ⊓ fixV L) n) ∨
      AlternatingNatural L V (V ⊓ fixV L) 6 ∨ BinaryNaturalSL L V (V ⊓ fixV L) 4 1 ∨
      BinaryNaturalSL L V (V ⊓ fixV L) 5 1 ∨ A7Four L V ⊥) :
    IsFFModule (autSub L V) := by
  have hZ : ∀ g ∈ L, ∀ z ∈ V ⊓ fixV L, g z = z := fun g hg z hz => hz.2 g hg
  rcases h with ⟨n, K, _, _, hK, π, hπ⟩ | ⟨n, K, _, _, hK, π, hπ⟩ | ⟨π, hπ⟩ | ⟨K, _, _, hK, π, hπ⟩ |
    ⟨K, _, _, hK, π, hπ⟩ | ⟨α, π, hπ⟩
  · have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    exact isFFModule_of_natSL hW hLs hZ le_rfl hπ
  · have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    exact isFFModule_of_natSp4 hW hLs hZ hπ
  · exact isFFModule_of_altDn6 hW hLs hZ hπ
  · have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    exact isFFModule_of_natSL hW hLs hZ (by norm_num) hπ
  · have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    exact isFFModule_of_natSL hW hLs hZ (by norm_num) hπ
  · exact isFFModule_of_a7Four hLs hπ

end CFSG.Quasithin.RonanD35
