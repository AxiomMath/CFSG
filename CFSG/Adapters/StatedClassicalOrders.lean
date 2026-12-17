module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.OrderReductions.LinearOrders
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder
import CFSG.Shared.Open.StatedAPI_2

public section

namespace CFSG.Open.StatedAPI

theorem card_of_statedClassicalModel_psl {X : Type} [Group X] {k p e : ℕ} (hk : 0 < k)
    (h : StatedClassicalModel X .PSL k p e) :
    Nat.card X = ((p ^ e) ^ (k * (k - 1) / 2) * ∏ i ∈ Finset.Icc 2 k, ((p ^ e) ^ i - 1)) /
      k.gcd (p ^ e - 1) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv,
    ← Nat.card_congr (Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj k K).toEquiv,
    OrderReductions.LinearOrders.card_projectiveSpecialLinear K k hk, hK]

end CFSG.Open.StatedAPI

end

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped commutatorElement

public theorem card_statedSL_three_zmod_three_kz3 : Nat.card (StatedSL 3 (ZMod 3)) = 5616 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [CFSG.Open.StatedAPI.card_statedSL_eq_prod (by norm_num : 1 ≤ 3), Nat.card_zmod]
  norm_num [Finset.prod_Icc_succ_top]

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section14

public theorem _root_.CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_seven {S : Type} [Group S]
    (h : CFSG.Open.StatedClassicalModel S .PSL 2 7 1) : Nat.card S = 168 := by
  rw [CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl (by norm_num) h]
  norm_num

end CFSG.LocalAnalysis.AGL81TheoremCD.Section14

namespace CFSG.CGT.PushingUpLit.SolK
open CFSG
open CFSG.Assembly.LowTwoRank

public theorem card_of_psl_three {X : Type} [Group X] {p f : ℕ}
    (h : StatedClassicalModel X .PSL 3 p f) :
    Nat.card X = ((p ^ f) ^ (3 * (3 - 1) / 2) * ∏ index ∈ Finset.Icc 2 3, ((p ^ f) ^ index - 1)) /
      Nat.gcd 3 (p ^ f - 1) :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl (by norm_num) h

end CFSG.CGT.PushingUpLit.SolK
