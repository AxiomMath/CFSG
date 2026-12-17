module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S21a

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup

section Helper

variable {G : Type} [Group G]

end Helper

section Statements

variable {G : Type} [Group G] [Finite G]

@[expose] def S21_NormalSp4 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ _ : Ctx21 D Ch, ∀ L ∈ calC D.M, ∀ n : ℕ, Odd n → IsSp4 (Bar2 L) n →
    (L.subgroupOf D.M).Normal

@[expose] def S21_17R (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ L ∈ calC D.M, ¬ (L.subgroupOf D.M).Normal →
    (∀ n : ℕ, ¬ IsSU3 (Bar2 L) n) ∧
    (∀ n : ℕ, IsPowTwo n → IsL2 (Bar2 L) n → (conjSetOf D.M L).ncard ≤ 2) ∧
    ((conjSetOf D.M L).ncard = 2 → IsL2 (Bar2 L) 2 → IsPowTwo c.n) ∧
    (∀ q : ℕ, q.Prime → 5 < q → ¬ IsL2Odd (Bar2 L) q) ∧
    (IsJ1 (Bar2 L) → CFSG.Open.evenRank G = 3)

end Statements

end CFSG.LocalAnalysis.UniquenessCase.UC22
