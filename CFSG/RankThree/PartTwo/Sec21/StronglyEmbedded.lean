module

public import CFSG.Open.GLBDefs
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.RankThree.PartTwo.Sec21

open CFSG.Open

variable {G : Type*} [Group G]

theorem mem_glbConj_iff {M : Subgroup G} {g x : G} : x ∈ GLBConj g M ↔ g * x * g⁻¹ ∈ M := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro hx
    exact ⟨g * x * g⁻¹, hx, by simp [mul_assoc]⟩

theorem not_dvd_card_inf_conj {p : ℕ} {M : Subgroup G} (hM : GLBStronglyEmbedded p M) {g : G}
    (hg : g ∉ M) : ¬ p ∣ Nat.card (M ⊓ GLBConj g M : Subgroup G) :=
  hM.2.2 g hg

theorem normalizer_le_of_glbStronglyEmbedded [Finite G] {p : ℕ} [Fact p.Prime] {M : Subgroup G}
    (hM : GLBStronglyEmbedded p M) {X : Subgroup G} (hXM : X ≤ M) (hX : IsPGroup p X)
    (hX1 : X ≠ ⊥) : Subgroup.normalizer (X : Set G) ≤ M := by
  intro g hg
  by_contra hgM
  apply not_dvd_card_inf_conj hM hgM
  have hle : X ≤ M ⊓ GLBConj g M := by
    intro x hx
    refine ⟨hXM hx, mem_glbConj_iff.mpr (hXM ?_)⟩
    exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx
  exact (dvd_card_of_isPGroup hX hX1).trans (Subgroup.card_dvd_of_le hle)

end CFSG.RankThree.PartTwo.Sec21
