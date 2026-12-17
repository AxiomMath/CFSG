module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.Defs
import CFSG.LocalAnalysis.GLTheoremB.I2810.OmegaCard

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.OmegaCentre

@[expose] def OmegaNoOddCover : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    ∀ (Z : Subgroup G) [Z.Normal], Z ≤ Subgroup.center G → Odd (Nat.card ↥Z) →
      (Nonempty ((G ⧸ Z) ≃* ↥(StatedOmega (StatedQuadPlus (n + 1) (ZMod 2)))) ∨
        Nonempty ((G ⧸ Z) ≃* ↥(StatedOmega (StatedQuadMinus (n + 1) (ZMod 2) 1 1)))) → Z = ⊥

variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

theorem centre_trivial_of_cover (hM : OmegaNoOddCover) (h : Setup28 W K S) (hR : Red28 W K S)
    {a : X} {U₁ U₂ : Subgroup X} {n : ℕ} (hn : 2 ≤ n) (hΩ : OmegaAny W K a U₁ U₂ n) :
    Subgroup.center ↥(bar W K) = ⊥ := by
  obtain ⟨ε, hε⟩ := OmegaCard.isOmegaTwo_quot hR hn hΩ
  refine hM n hn ↥(bar W K) hR.quasi.1.commutator_eq_top (Subgroup.center ↥(bar W K)) le_rfl
    (centre_odd h) ?_
  cases ε
  · exact Or.inr hε
  · exact Or.inl hε

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.OmegaCentre
