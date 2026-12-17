module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.ASVolI.ChIJK

variable {G : Type} [Group G]

structure IsSplitBNPair (p : ℕ) (B N : Subgroup G) : Prop where
  gen : B ⊔ N = ⊤
  normal_inter : ((B ⊓ N).subgroupOf N).Normal
  coxeter : ∃ S : Set G, (∀ s ∈ S, s ∈ N ∧ s ∉ B ∧ s ^ 2 ∈ B) ∧
    Subgroup.closure S ⊔ (B ⊓ N) = N ∧
    (∀ s ∈ S, ∀ w ∈ N, ∀ b ∈ B, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      s * b * w = b₁ * w * b₂ ∨ s * b * w = b₁ * (s * w) * b₂) ∧
    (∀ s ∈ S, ∃ b ∈ B, s * b * s ∉ B)
  split : ∃ U : Subgroup G, U ≤ B ∧ (U.subgroupOf B).Normal ∧ IsPGroup p U ∧ ¬ p ∣ U.index ∧
    U ⊓ N = ⊥ ∧ U ⊔ (B ⊓ N) = B ∧ (⨅ n ∈ N, CFSG.conjugate B n) = B ⊓ N

end CFSG.ASVolI.ChIJK

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open Subgroup
open CFSG.ASVolI.ChIJK (IsSplitBNPair)

public theorem chev2star_ne_top_of_dvd_card {S : Type} [Group S] {p : ℕ} {B N : Subgroup S}
    (hBN : IsSplitBNPair p B N) (hp : p ∣ Nat.card S) : B ≠ ⊤ := by
  rintro rfl
  obtain ⟨U, -, -, -, hUi, hUN, -, hsat⟩ := hBN.split
  have hconj : ∀ g : S, CFSG.conjugate (⊤ : Subgroup S) g = ⊤ := fun g =>
    Subgroup.map_top_of_surjective _ (MulAut.conj g⁻¹).surjective
  simp only [hconj, iInf_top, top_inf_eq] at hsat
  rw [← hsat, inf_top_eq] at hUN
  rw [hUN, Subgroup.index_bot] at hUi
  exact hUi hp

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
