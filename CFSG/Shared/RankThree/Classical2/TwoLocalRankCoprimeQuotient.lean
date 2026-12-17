module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
import CFSG.RankThree.Classical2.TwoLocalRankCoprimeQuotient

namespace CFSG.RankThree.PartTwo.Sec4.Census
open CFSG
open CFSG.Assembly.RankThreeEven (projSL localRank)
open scoped MatrixGroups

public theorem pRank_quotient_pCore_two {G : Type*} [Group G] [Finite G] (hO2 : pCore 2 G ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.Open.pRank p (⊤ : Subgroup (G ⧸ pCore 2 G)) = localRank p G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 (pCore 2 G) := pCore_isPGroup
  obtain ⟨k, hk⟩ := h2.exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    exact hO2 (Subgroup.eq_bot_of_card_eq _ hk)
  have hpN : ¬ p ∣ Nat.card (pCore 2 G) := by
    rw [hk]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have heven : Even (Nat.card (pCore 2 G)) := by
    rw [hk]
    exact (Nat.even_pow' hk0).mpr even_two
  have : (pCore 2 G).Normal := pCore_normal
  obtain ⟨h1, h2⟩ := CFSG.RankThree.Classical2.localRank_eq_pRank_of_even hp hp2 (pCore 2 G) hpN
    heven
  exact (h1.trans h2).symm

end CFSG.RankThree.PartTwo.Sec4.Census
