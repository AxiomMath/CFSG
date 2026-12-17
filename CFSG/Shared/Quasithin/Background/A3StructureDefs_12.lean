module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Assembly.OrderReductions.LinearOrders
import CFSG.LieType.Simplicity.Classical

namespace CFSG.Quasithin.H13.Case4Fix

public theorem prime_dvd_card_of_isPSL_two {X : Type} [Group X] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsPSL 2 p 1 X) : p ∣ Nat.card X := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  have hcard : Nat.card X = ((p ^ 1) ^ (2 * (2 - 1) / 2) *
      ∏ i ∈ Finset.Icc 2 2, ((p ^ 1) ^ i - 1)) / Nat.gcd 2 (p ^ 1 - 1) := by
    rw [Nat.card_congr e.toEquiv,
      ← Nat.card_congr (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2
        K).toEquiv,
      CFSG.OrderReductions.LinearOrders.card_projectiveSpecialLinear K 2 (by norm_num), hK]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hg : Nat.gcd 2 (p ^ 1 - 1) = 2 := by
    rw [pow_one]
    exact Nat.gcd_eq_left (even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd odd_one))
  rw [hg] at hcard
  simp only [pow_one, show 2 * (2 - 1) / 2 = 1 by norm_num, Finset.Icc_self,
    Finset.prod_singleton] at hcard
  have h2 : 2 ∣ p ^ 2 - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd.pow odd_one)
  rw [hcard, Nat.mul_div_assoc _ h2]
  exact Dvd.intro _ rfl

end CFSG.Quasithin.H13.Case4Fix

namespace CFSG.Quasithin.H13.S127

public theorem isSimpleGroup_of_isPSL {X : Type} [Group X] (h : IsPSL 2 2 2 X) : IsSimpleGroup X :=
  (CFSG.LieType.Simplicity.fam_PSL_simplicity _ 2 2 2 h).2

end CFSG.Quasithin.H13.S127
