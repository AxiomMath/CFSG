module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.LocalCore

namespace CFSG.QuasithinUnique
open CFSG.Open
variable {G : Type} [Group G]

public theorem ne_top_of_pCoreOf_ne_bot_of_simple [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) {P : Subgroup G} (hP : pCoreOf 2 P ≠ ⊥) : P ≠ ⊤ := by
  rintro rfl
  have hnorm : (pCoreOf 2 (⊤ : Subgroup G)).Normal := by
    have hle : (⊤ : Subgroup G) ≤ Subgroup.normalizer (pCoreOf 2 (⊤ : Subgroup G) : Set G) :=
      CFSG.RankThreeCoreUniqueness.Helpers.localGroup_le_normalizer_pCoreOf 2 ⊤
    exact Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp hle)
  rcases hnorm.eq_bot_or_eq_top with h | h
  · exact hP h
  · have h2 : IsPGroup 2 (⊤ : Subgroup G) :=
      h ▸ CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_isPGroup 2 ⊤
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG2 : IsPGroup 2 G := h2.of_equiv Subgroup.topEquiv
    obtain ⟨a, b, hab⟩ := hnonab
    have : Nontrivial G := ⟨⟨a, 1, fun h => hab (by rw [h]; simp)⟩⟩
    have hZ : Nontrivial (Subgroup.center G) := hG2.center_nontrivial
    have hcomm : ∀ x y : G, x * y = y * x := by
      rcases (Subgroup.center G).normal_of_characteristic.eq_bot_or_eq_top with hc | hc
      · exfalso
        obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hZ.exists_pair_ne
        rw [hc, Subgroup.mem_bot] at hx hy
        exact hxy (Subtype.ext (hx.trans hy.symm))
      · intro x y
        have hx : x ∈ Subgroup.center G := hc ▸ Subgroup.mem_top x
        exact (Subgroup.mem_center_iff.mp hx y).symm
    exact hab (hcomm a b)

end CFSG.QuasithinUnique
