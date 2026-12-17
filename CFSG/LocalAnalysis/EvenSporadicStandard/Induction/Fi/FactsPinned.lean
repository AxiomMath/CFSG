module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Fi.FactsGen
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Hyp.RowFacts
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.Thm24Gen
public import CFSG.Sporadic.Fi22.Simple
public import CFSG.Sporadic.Fi24.Simple
import CFSG.Mathlib.Data.Nat.Factorial.Basic

public section

set_option linter.unusedSectionVars false

namespace CFSG.EvenSporadicStandard.Induction.Fi

open Subgroup CFSG.Blueprint.NativeSporadic CFSG.EvenSporadicStandard.Solomon78
  CFSG.EvenSporadicStandard.Induction.Hyp

section Pinned

theorem pinNotExc22 : SporadicNotExc .Fi22 :=
  fiSporadicNotExc_of_card (c := 50543) fi22_card (by norm_num) (by norm_num) (by norm_num)

theorem pinNotExc23 : SporadicNotExc .Fi23 :=
  fiSporadicNotExc_of_card (c := 2014801) pinCard23 (by norm_num) (by norm_num) (by norm_num)

theorem pinNotExc24 : SporadicNotExc .Fi24Prime :=
  fiSporadicNotExc_of_card (c := 135909026) fi24_card (by norm_num) (by norm_num) (by norm_num)

theorem pinFi23Excl22 : Fi23Excl .Fi22 :=
  fi23Excl_of_card_ne fi23_simple pinCard23 (by norm_num) fi22_card (by norm_num)

theorem pinFi23Excl24 : Fi23Excl .Fi24Prime :=
  fi23Excl_of_card_ne fi23_simple pinCard23 (by norm_num) fi24_card (by norm_num)

theorem pinThm24Hex22 (lo : LieModelOrders) : Thm24Hex .Fi22 :=
  fun X _ hq hodd hX => thm24Hex_of_card lo (fun _ _ h => card_of_isSporadic fi22_card h)
    (by norm_num) (fun n => factorial_div_two_ne_aux (n₀ := 16)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) n) X hq hodd hX

theorem pinThm24Hex23 (lo : LieModelOrders) : Thm24Hex .Fi23 :=
  fun X _ hq hodd hX => thm24Hex_of_card lo (fun _ _ h => card_of_isSporadic pinCard23 h)
    (by norm_num) (fun n => factorial_div_two_ne_aux (n₀ := 20)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) n) X hq hodd hX

theorem pinThm24Hex24 (lo : LieModelOrders) : Thm24Hex .Fi24Prime :=
  fun X _ hq hodd hX => thm24Hex_of_card lo (fun _ _ h => card_of_isSporadic fi24_card h)
    (by norm_num) (fun n => factorial_div_two_ne_aux (n₀ := 24)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) n) X hq hodd hX

end Pinned

end CFSG.EvenSporadicStandard.Induction.Fi
