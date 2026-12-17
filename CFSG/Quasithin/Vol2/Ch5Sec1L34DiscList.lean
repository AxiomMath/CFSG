module

public import CFSG.Quasithin.Vol2.Ch5Sec1L34Inputs
public import CFSG.Quasithin.Vol2.F134Orders
public import CFSG.Quasithin.Vol2.F134Ree
public import CFSG.Quasithin.Vol2.F134Tits
public import CFSG.Sporadic.Schreier.M23Base
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.Sporadic.J4
import CFSG.Shared.Timmesfeld.Orders.Exceptional

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.QuasithinUnique CFSG.Quasithin CFSG.Assembly.LowTwoRank

theorem simpleThreePrimeSuzukiFact :
    SimpleThreePrimeSuzukiFact := by
  intro S _ _ _ hL h3
  rcases hL with ⟨m, h5, -, ⟨e⟩⟩ | ⟨p, -, -, ⟨f, -, hm⟩ | hm | hm⟩ |
      ⟨⟨f, ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, hm⟩⟩ |
        hm⟩ | ⟨m, hm4, hm⟩ | ⟨s, hs, ⟨e⟩⟩
  · apply absurd _ h3
    rw [Nat.card_congr e.toEquiv]
    exact CFSG.three_dvd_card_alternating m (by omega)
  · exact absurd (F134.three_dvd_card_of_statedPSL_two hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSL_three hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSU_three hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSL_two hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSL_three hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSU_three hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSp_two_two hm) h3
  · exact absurd (F918V3T3.three_dvd_card_of_G2 hm) h3
  · exact absurd (F918V3T3.three_dvd_card_of_trialityD4 hm) h3
  · exact absurd (F134.three_dvd_card_of_twistedF4 hm) h3
  · exact ⟨f, hm⟩
  · exact absurd (F134.three_dvd_card_of_tits hm) h3
  · exact absurd (F134.three_dvd_card_of_statedPSL_four_five hm4 hm) h3
  · apply absurd _ h3
    rw [Nat.card_congr e.toEquiv]
    exact three_dvd_card_carrier hs

end CFSG.Quasithin.H13
