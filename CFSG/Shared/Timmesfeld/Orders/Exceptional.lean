module

public import CFSG.Blueprint.Catalog
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Timmesfeld.Orders.Exceptional

namespace CFSG.Quasithin.F918V3T3
open CFSG.Open
open CFSG.Blueprint

public theorem three_dvd_card_of_G2
    {S : Type} [Group S] {f : ℕ} (h : ChevalleyExceptionalModel S .G2 2 f) :
    3 ∣ Nat.card S := by
  rw [CFSG.Timmesfeld.card_chevalleyExceptionalModel_two h]
  exact Dvd.dvd.mul_left (three_dvd_sq_sub_one f) _

end CFSG.Quasithin.F918V3T3

namespace CFSG.Quasithin.F918V3T3
open CFSG.Open
open CFSG.Blueprint

public theorem three_dvd_card_of_trialityD4
    {S : Type} [Group S] {f : ℕ} (h : ChevalleyExceptionalModel S .trialityD4 2 f) :
    3 ∣ Nat.card S := by
  rw [CFSG.Timmesfeld.card_chevalleyExceptionalModel_two h]
  exact Dvd.dvd.mul_left (three_dvd_sq_sub_one f) _

end CFSG.Quasithin.F918V3T3
