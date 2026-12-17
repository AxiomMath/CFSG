module

public import CFSG.RankThree.PartTwo.Sec19.Census194.Defs
public import CFSG.LocalAnalysis.SectionRank.PRank

public section

namespace CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194

open CFSG CFSG.RankThree.PartTwo.Sec19

@[expose] def TooBig (G : Type) [Group G] [Finite G] : Prop :=
  ∃ r : ℕ, r.Prime ∧ ((r = 3 ∧ 4 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup G)) ∨
    (3 < r ∧ 3 ≤ CFSG.Open.pRank r (⊤ : Subgroup G)))

theorem tooBig_of_three {G : Type} [Group G] [Finite G]
    (h : 4 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup G)) : TooBig G :=
  ⟨3, Nat.prime_three, Or.inl ⟨rfl, h⟩⟩

theorem tooBig_of_prime {G : Type} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (h : 3 ≤ CFSG.Open.pRank r (⊤ : Subgroup G)) : TooBig G :=
  ⟨r, hr, Or.inr ⟨hr3, h⟩⟩

theorem Census194RankHyp.false_of_tooBig {Y : Type} [Group Y] [Finite Y]
    (h : Census194RankHyp Y) (ht : TooBig Y) : False := by
  obtain ⟨r, hr, ⟨rfl, h4⟩ | ⟨hr3, h3⟩⟩ := ht
  · have := h.pRank_three
    omega
  · have := h.pRank_prime r hr hr3
    omega

theorem _root_.CFSG.RankThree.PartTwo.Sec19.Census194RankHyp.false_of_tooBig {Y : Type}
    [Group Y] [Finite Y] (h : Census194RankHyp Y) (ht : TooBig Y) : False :=
  CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194.Census194RankHyp.false_of_tooBig h ht

theorem TooBig.of_mulEquiv {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') (h : TooBig G) : TooBig G' := by
  obtain ⟨r, hr, ⟨rfl, h4⟩ | ⟨hr3, h3⟩⟩ := h
  · exact tooBig_of_three (by rwa [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) e])
  · exact tooBig_of_prime hr hr3 (by
      rwa [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv hr.one_lt e])

theorem TooBig.of_injective {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
    (f : G →* G') (hf : Function.Injective f) (h : TooBig G) : TooBig G' := by
  obtain ⟨r, hr, ⟨rfl, h4⟩ | ⟨hr3, h3⟩⟩ := h
  · exact tooBig_of_three
      (h4.trans (CFSG.SectionRank.pRank_top_le_of_injective (by norm_num) f hf))
  · exact tooBig_of_prime hr hr3
      (h3.trans (CFSG.SectionRank.pRank_top_le_of_injective hr.one_lt f hf))

noncomputable def mulEquivQuotientCenterOfEqBot {Y : Type} [Group Y]
    (h : Subgroup.center Y = ⊥) : Y ≃* Y ⧸ Subgroup.center Y :=
  (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq h.symm)

end CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194
