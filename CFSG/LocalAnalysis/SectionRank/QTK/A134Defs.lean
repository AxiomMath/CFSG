module

public import CFSG.Quasithin.Background.A3Structure38Facts
import CFSG.GroupTheory.ElementaryAbelianTransport

public section

namespace CFSG.SectionRank.QTK

open Subgroup CFSG.LocalCores

@[expose] def IsoComponentBound (H : Type) [Group H] [Finite H] (r : ℕ) : Prop :=
  (∀ L₁ L₂ : Subgroup H, CFSG.IsComponent L₁ → CFSG.IsComponent L₂ → L₁ ≠ L₂ →
      Nonempty (↥L₁ ≃* ↥L₂) → ∀ R : Subgroup (↥L₁ ⧸ center ↥L₁), R ≠ ⊥ → IsPGroup 2 R →
        CFSG.Open.pRank r (normalizer (R : Set (↥L₁ ⧸ center ↥L₁))) +
          CFSG.Open.pRank r (⊤ : Subgroup (↥L₂ ⧸ center ↥L₂)) ≤ 2) ∧
    (∀ L₁ L₂ L₃ : Subgroup H, CFSG.IsComponent L₁ → CFSG.IsComponent L₂ → CFSG.IsComponent L₃ →
      L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ → Nonempty (↥L₁ ≃* ↥L₂) → Nonempty (↥L₁ ≃* ↥L₃) →
        ∀ R : Subgroup (↥L₁ ⧸ center ↥L₁), R ≠ ⊥ → IsPGroup 2 R →
          CFSG.Open.pRank r (normalizer (R : Set (↥L₁ ⧸ center ↥L₁))) +
            CFSG.Open.pRank r (⊤ : Subgroup (↥L₂ ⧸ center ↥L₂)) +
              CFSG.Open.pRank r (⊤ : Subgroup (↥L₃ ⧸ center ↥L₃)) ≤ 2)

@[expose] def QTLayerCentreFactOne : Prop :=
  ∀ (H : Type) [Group H] [Finite H], CFSG.Quasithin.IsQuasithin H →
    CFSG.SectionRank.IsKGroupCat H →
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ Nat.card (center ↥(CFSG.layer H)) →
      IsoComponentBound H r ∨
      (r = 3 ∧ ∃ L₁ L₂ : Subgroup H, CFSG.IsComponent L₁ ∧ CFSG.IsComponent L₂ ∧ L₁ ≠ L₂ ∧
        CFSG.layer H = L₁ ⊔ L₂ ∧ (Nonempty (↥L₁ ≃* ↥L₂) →
          CFSG.Quasithin.IsSU3 8 ↥L₁ ∧ CFSG.Open.pRank 3 (L₁ ⊔ L₂) = 3))

@[expose] def QTA134List : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
    CFSG.Milestones.SQTKSimpleList S →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ∀ R : Subgroup S, R ≠ ⊥ → IsPGroup 2 R →
      CFSG.Open.pRank r (normalizer (R : Set S)) + CFSG.Open.pRank r (⊤ : Subgroup S) ≤ 2) →
    CFSG.Quasithin.A134Types S

theorem isSU3_of_mulEquiv {X Y : Type} [Group X] [Group Y] {q : ℕ} (e : X ≃* Y)
    (h : CFSG.Quasithin.IsSU3 q Y) : CFSG.Quasithin.IsSU3 q X := by
  obtain ⟨K, hF, hfin, hK, ⟨e'⟩⟩ := h
  exact ⟨K, hF, hfin, hK, ⟨e.trans e'⟩⟩

end CFSG.SectionRank.QTK
