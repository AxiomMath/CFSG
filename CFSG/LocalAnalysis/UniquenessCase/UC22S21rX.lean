module

public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.LocalAnalysis.UniquenessCase.UC22S21a
public import CFSG.LocalAnalysis.UniquenessCase.UCFront12
public import CFSG.Quasithin.Background.F1Models

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

@[expose] def S21_22U3 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ H₁ ∈ hSet D.T D.M, ∀ H₂ ∈ hSet D.T D.M, c.L0 ≤ H₁ ⊓ H₂ →
    (∀ X : Subgroup G, X ≤ D.M → D.T ≤ X →
      (F12.InF 1 (⊤ : Subgroup (Bar2 X)) ∨ Group.IsSolvable ↥X) →
      (X : Set G) = ((H₁ ⊓ X : Subgroup G) : Set G) * ((H₂ ⊓ X : Subgroup G) : Set G)) →
    ⁅Hinf D.M, oTwoFOf D.M⁆ ≤ CFSG.Open.pCoreOf 2 D.M →
      ∀ p ∈ D.sig, CFSG.Open.pRank p (barPreimage D.M (centE D.M)) = 0

@[expose] def S21_22U4 (D : Data G) (Ch : Choice2011 G) : Prop :=
  H1930 D → ∀ c : Ctx21 D Ch, ∀ H₁ ∈ hSet D.T D.M, ∀ H₂ ∈ hSet D.T D.M, c.L0 ≤ H₁ ⊓ H₂ →
    (∀ X : Subgroup G, X ≤ D.M → D.T ≤ X →
      (F12.InF 1 (⊤ : Subgroup (Bar2 X)) ∨ Group.IsSolvable ↥X) →
      (X : Set G) = ((H₁ ⊓ X : Subgroup G) : Set G) * ((H₂ ⊓ X : Subgroup G) : Set G)) →
    ⁅Hinf D.M, oTwoFOf D.M⁆ ≤ CFSG.Open.pCoreOf 2 D.M →
    (∀ p ∈ D.sig, CFSG.Open.pRank p (barPreimage D.M (centE D.M)) = 0) →
    3 < CFSG.Open.evenRank G → ∀ L ∈ calC D.M, (conjSetOf D.M L).ncard = 2 →
      (∃ n : ℕ, 2 < n ∧ (IsL2 (Bar2 L) n ∨ IsSz (Bar2 L) n)) → False

end CFSG.LocalAnalysis.UniquenessCase.UC22

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem nontrivial_bar2_of_perfect {H : Type} [Group H] [Finite H] {Y : Subgroup H}
    (hperf : ⁅Y, Y⁆ = Y) (hne : Y ≠ ⊥) : Nontrivial (Bar2 Y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have htop : CFSG.pCore 2 ↥Y = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (QuotientGroup.mk x : Bar2 Y) = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff x).mp hx
  have hP : IsPGroup 2 ↥(CFSG.pCore 2 ↥Y) := CFSG.pCore_isPGroup
  rw [htop] at hP
  exact hne (eq_bot_of_perfect_of_isPGroup hperf (hP.of_equiv Subgroup.topEquiv))

end CFSG.LocalAnalysis.UniquenessCase.UC22
