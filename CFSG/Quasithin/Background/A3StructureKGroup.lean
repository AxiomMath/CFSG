module

public import CFSG.Open.SQTKSimpleListTauCeti
public import CFSG.LocalAnalysis.SectionRank.Induction

public section

namespace CFSG.Quasithin

open CFSG.Assembly CFSG.Open.SQTKTauCeti

theorem sqt_iff {G : Type} [Group G] [Finite G] :
    StronglyQuasithin G ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → CFSG.Open.pRank p (⊤ : Subgroup G) ≤ 2 :=
  Iff.rfl

theorem sqt_subgroup {G : Type} [Group G] [Finite G] (hG : StronglyQuasithin G)
    (Y : Subgroup G) : StronglyQuasithin ↥Y := fun p hp hp2 =>
  (CFSG.SectionRank.pRank_top_le_of_injective hp.one_lt Y.subtype Y.subtype_injective).trans
    (hG p hp hp2)

theorem sqt_quotient_two_group {G : Type} [Group G] [Finite G] (hG : StronglyQuasithin G)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup 2 P) : StronglyQuasithin (G ⧸ P) :=
  fun p hp hp2 => by
    have h : CFSG.Open.pRank p (⊤ : Subgroup G) ≤ 2 := hG p hp hp2
    have h2 := H13.Ch4.CentK.pRank_quotient_two_top P hP hp hp2
    show CFSG.Open.pRank p (⊤ : Subgroup (G ⧸ P)) ≤ 2
    rw [h2]
    exact h

end CFSG.Quasithin
