module

public import CFSG.Goldschmidt75.Sig31Main
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.Goldschmidt75

open CFSG.Open CFSG.Goldschmidt Subgroup

variable {G : Type} [Group G] [Finite G] {T : Sylow 2 G} {S₁ S₂ : Subgroup G}

theorem mem_normalizer_of_unique {W : Subgroup G}
    (hW : ∀ B₁ B₂ : Subgroup G, B₁ ≤ S₁ → B₂ ≤ S₂ → B₁ ≠ ⊥ → B₂ ≠ ⊥ →
      W ∈ NSet (B₁ ⊔ B₂) ∧ ∀ X ∈ NSet (B₁ ⊔ B₂), X ≤ W)
    {B₁ B₂ : Subgroup G} (hB₁ : B₁ ≤ S₁) (hB₂ : B₂ ≤ S₂) (hB₁1 : B₁ ≠ ⊥) (hB₂1 : B₂ ≠ ⊥) {g : G}
    (hg₁ : g ∈ normalizer (B₁ : Set G)) (hg₂ : g ∈ normalizer (B₂ : Set G)) :
    g ∈ normalizer (W : Set G) := by
  obtain ⟨hWN, hle⟩ := hW B₁ B₂ hB₁ hB₂ hB₁1 hB₂1
  have h1 := NSet_conjSub g hWN
  rw [conjSub_sup, G2.conjSub_eq_of_mem_normalizer hg₁, G2.conjSub_eq_of_mem_normalizer hg₂] at h1
  have hcard : Nat.card W ≤ Nat.card (conjSub g W) := by
    unfold conjSub
    rw [Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective]
  exact ComponentClassification.Asc75Lemma31.mem_normalizer_of_conjSub_eq (Subgroup.eq_of_le_of_card_ge (hle _ h1) hcard)

end CFSG.Goldschmidt75
