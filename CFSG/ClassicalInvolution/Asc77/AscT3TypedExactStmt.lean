module

public import CFSG.ClassicalInvolution.Asc77.AscT3Stmt

public section

namespace CFSG.ClassicalInvolution.Asc77.T3Typed

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Asc77.T3

variable (p f : ℕ) [Fact p.Prime]

@[expose] def Thm3CommBelowExact (n : ℕ) : Prop :=
  p ≠ 2 → 5 ≤ p ^ f →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G < n → classicalInvolutionOddCore G = ⊥ →
      ∀ Ω : Set (Subgroup G), HypOmegaMod p f Ω → ∀ K ∈ Ω, ¬ AEmpty Ω K →
        aStar Ω K = vStar Ω K ∧
          ∀ L ∈ Ω, L ∉ vStar Ω K → ∀ M ∈ vStar Ω K, ⁅L, M⁆ ≤ oddCoreOf L ⊓ oddCoreOf M

@[expose] def Thm3LieBelowExact (n : ℕ) : Prop :=
  p ≠ 2 → 5 ≤ p ^ f →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G < n → classicalInvolutionOddCore G = ⊥ →
      ∀ Ω : Set (Subgroup G), HypOmegaMod p f Ω → ∀ K ∈ Ω, ¬ AEmpty Ω K →
        SectionLieType p f Ω (omegaGen (aStar Ω K)) .G2 0

@[expose] def Thm3TypedBelowExact (n : ℕ) : Prop :=
  Thm3CommBelowExact p f n ∧ Thm3LieBelowExact p f n

end CFSG.ClassicalInvolution.Asc77.T3Typed

end

namespace CFSG.ClassicalInvolution.Asc77.Thompson
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] {Ω : Set (Subgroup G)}

public theorem mem_dComp_conjSub (hΩ : ConjInvariant Ω) {K J : Subgroup G} (h : J ∈ dComp Ω K) (g : G) :
    conjSub g J ∈ dComp Ω (conjSub g K) := by
  have h' : Relation.ReflTransGen (fun M N : Subgroup G => N ∈ Ω ∧ Disconnected.dAdj Ω M N) K J :=
    h
  clear h
  show Relation.ReflTransGen (fun M N : Subgroup G => N ∈ Ω ∧ Disconnected.dAdj Ω M N) _ _
  induction h' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨hΩ g c hbc.1, ?_⟩
    rcases hbc.2 with h | h
    · exact Or.inl (omegaNbr_conj hΩ h g)
    · exact Or.inr (omegaNbr_conj hΩ h g)

end CFSG.ClassicalInvolution.Asc77.Thompson
