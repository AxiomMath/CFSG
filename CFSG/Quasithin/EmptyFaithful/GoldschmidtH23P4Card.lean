module

public import CFSG.Quasithin.Background.C2Blocks

public section

namespace CFSG.Quasithin.H23P4

open CFSG.QuasithinUnique CFSG.Quasithin

theorem card_altHeart_seven : Nat.card (AltHeart 7) = 2 ^ 6 := by
  have hbot : constWeight 7 = ⊥ := constWeight_eq_bot_of_odd (by decide)
  have h2 : Nat.card (AltHeart 7) = (constWeight 7).index := rfl
  rw [h2, hbot, AddSubgroup.index_bot, C48Pf.card_evenWeight 7 (by norm_num)]

theorem card_altHeart_six : Nat.card (AltHeart 6) = 2 ^ 4 := by
  have h1 : (constWeight 6).index * Nat.card (constWeight 6) = Nat.card ↥(evenWeight 6) :=
    AddSubgroup.index_mul_card (constWeight 6)
  rw [card_constWeight_six, C48Pf.card_evenWeight 6 (by norm_num)] at h1
  have h2 : Nat.card (AltHeart 6) = (constWeight 6).index := rfl
  rw [h2]
  omega

end CFSG.Quasithin.H23P4
