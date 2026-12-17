module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Timmesfeld.Orders.ClassicalLinear

namespace CFSG.Quasithin.B69

public theorem card_psu_three_mul {X : Type} [Group X] {p e : ℕ} (h : IsPSU 3 p e X) :
    Nat.card X * Nat.gcd 3 (p ^ e + 1) =
      (p ^ e) ^ 3 * (((p ^ e) ^ 2 - 1) * ((p ^ e) ^ 3 + 1)) :=
  GH74.Generic.S1.kl5_card_mul_gcd_psu_three h

end CFSG.Quasithin.B69

namespace CFSG.Quasithin.Vol2.Ch11.SecA.C11P9B

public theorem card_mul_gcd_of_isPSL3' {X : Type} [Group X] {p e : ℕ} (h : IsPSL 3 p e X) :
    Nat.card X * Nat.gcd 3 (p ^ e - 1) = (p ^ e) ^ 3 * (((p ^ e) ^ 2 - 1) * ((p ^ e) ^ 3 - 1)) := by
  obtain ⟨⟨hp, -⟩, K, _, _, hK, ⟨φ⟩⟩ := h
  rw [Nat.card_congr φ.toEquiv, CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSL
    (n := 3) (by norm_num), hK, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.prod_pair (by norm_num), show (3 * (3 - 1) / 2 : ℕ) = 3 from rfl]
  refine Nat.div_mul_cancel ((Nat.gcd_dvd_right 3 (p ^ e - 1)).trans ?_)
  refine Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _
  rw [cube_sub_one (p ^ e) (Nat.one_le_pow _ _ hp.pos)]
  exact Dvd.intro _ rfl

end CFSG.Quasithin.Vol2.Ch11.SecA.C11P9B
