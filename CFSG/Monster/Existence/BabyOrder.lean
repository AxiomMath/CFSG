module

public import CFSG.Monster.Existence.DLevelRank
public import CFSG.Monster.AxisCount.BabySetup
public import Certificates.Certificate3014
public import Certificates.Certificate3019
public import Certificates.Certificate3026
public import Certificates.Certificate3028
public import Certificates.Certificate3048
public import Certificates.Certificate3049
public import Certificates.Certificate3050
public import Certificates.Certificate3051
public import Certificates.Certificate3103
public import Certificates.Certificate3109
public import Certificates.Certificate6001
public import Certificates.Certificate6002
public import Certificates.Certificate6003
public import Certificates.Certificate6004
public import Certificates.Certificate6007
public import Certificates.Certificate16026
public import Certificates.Certificate3027
public import CFSG.Monster.AxisCount.BabyCoverSpec

public section

namespace CFSG.Monster.Existence

theorem card_nativeB :
    Nat.card CFSG.Blueprint.NativeSporadic.B = CFSG.Open.monsterBabyOrder :=
  card_Cbar_eq_card_B.symm.trans AxisCount.Baby.natCard_Cbar_eq_monsterBabyOrder

end CFSG.Monster.Existence

end

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open CFSG.Blueprint

public theorem factorization_B_seven :
    (Nat.card NativeSporadic.B).factorization 7 = 2 := by
  rw [CFSG.Monster.Existence.card_nativeB,
    show CFSG.Open.monsterBabyOrder = 7 ^ 2 * 84791458800539310024032256000000 by decide,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance

namespace CFSG.HardMathSupport.Foote.E27
open CFSG.Blueprint

public theorem factorization_card_nativeB :
    (Nat.card NativeSporadic.B).factorization 3 = 13 := by
  have h2 : CFSG.Open.monsterBabyOrder =
      3 ^ 13 * (2 ^ 41 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    unfold CFSG.Open.monsterBabyOrder
    ring
  rw [CFSG.Monster.Existence.card_nativeB, h2, Nat.factorization_mul (by positivity)
    (by positivity), add_apply, Nat.Prime.factorization_pow Nat.prime_three,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

end CFSG.HardMathSupport.Foote.E27

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary.BScal
open CFSG.Blueprint

public theorem factorization_card_B_five :
    (Nat.card NativeSporadic.B).factorization 5 = 6 := by
  rw [CFSG.Monster.Existence.card_nativeB,
    show CFSG.Open.monsterBabyOrder = 5 ^ 6 * 265906014798491276235365154816 by
      unfold CFSG.Open.monsterBabyOrder; norm_num,
    Nat.factorization_mul (by positivity) (by positivity), add_apply,
    Nat.Prime.factorization_pow Nat.prime_five, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary.BScal
