module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2CoprimeSylowCyclic
public import CFSG.LocalAnalysis.SectionRank.PRank
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_Defs

public section

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census

open CFSG.HardMathSupport.Timmesfeld.ComponentBalance

theorem pRank_three_le_one_of_isL2TwoPowOdd {G : Type} [Group G] [Finite G]
    (hG : IsL2TwoPowOdd G) : CFSG.Open.pRank 3 (⊤ : Subgroup G) ≤ 1 := by
  obtain ⟨n, hn, hn1, ⟨e⟩⟩ := hG
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hK : Nat.card (GaloisField 2 n) = 2 ^ n := by
    exact GaloisField.card 2 n (by omega)
  have h7 : 7 ≤ Nat.card (GaloisField 2 n) := by
    rw [hK]
    calc 7 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
  have hcop : Nat.Coprime 3 (Nat.card (GaloisField 2 n)) := by
    rw [hK]
    exact Nat.Coprime.pow_right _ (by norm_num)
  have hcyc := GorensteinWalter.psl2_sylow_isCyclic_of_coprime_field_card
    (GaloisField 2 n) hK h7 3 (by norm_num) hcop
  rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) e]
  exact pRank_three_le_one_of_sylow_cyclic hcyc

end CFSG.HardMathSupport.Timmesfeld.Tables.Census
