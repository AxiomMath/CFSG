module

public import CFSG.RankThree.GF2n.Parrott.Section5Lemma53

public section

namespace CFSG.RankThree.GF2n.Parrott

open CFSG CFSG.ABGLocalTools Subgroup
open CFSG.GH74.GLS.C3.Layer1.Back (isSylowOf_conjugate conjugate_centralizer_singleton)

variable {G : Type} [Group G] [Finite G]

theorem conjugate_zpowers_ne_of_elementaryAbelian_or_card {a b : G} {Ta : Subgroup G}
    (hTa : IsSylowOf 2 Ta (centralizer ({a} : Set G))) (hTac : Nat.card Ta = 2 ^ 7)
    (hnoE : ∀ F : Subgroup G, F ≤ Ta → Nat.card F = 16 →
      ¬ ((∀ x ∈ F, ∀ y ∈ F, x * y = y * x) ∧ ∀ x ∈ F, x * x = 1))
    (hb : (∃ E : Subgroup G, E ≤ centralizer ({b} : Set G) ∧ Nat.card E = 16 ∧
        (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x * x = 1) ∨
      ∃ T : Subgroup G, IsSylowOf 2 T (centralizer ({b} : Set G)) ∧ Nat.card T = 2 ^ 5)
    (g : G) : CFSG.conjugate (zpowers a) g ≠ zpowers b := by
  rcases hb with ⟨E, hEb, hEc, hEab, hE2⟩ | ⟨T, hT, hTc⟩
  · exact conjugate_zpowers_ne_of_elementaryAbelian hTa hnoE hEb hEc hEab hE2 g
  · intro hconj
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hS : IsSylowOf 2 (CFSG.conjugate Ta g) (centralizer ({b} : Set G)) := by
      rw [← conjugate_centralizer_singleton_eq hconj]
      exact isSylowOf_conjugate hTa g
    have h7 : (2 : ℕ) ^ 7 = 2 ^ 5 := by
      rw [← hTac, ← GH74.GLS.Stage1.Thm3.Sec8.conjugate_card Ta g, hS.card_eq, ← hT.card_eq, hTc]
    norm_num at h7

end CFSG.RankThree.GF2n.Parrott
