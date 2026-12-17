module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.RankThree.PartTwo.KFacts.K71Item119

public section

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

open CFSG.Assembly.RankThreeEven (projSL)
open TauCeti (PrimePower LieTypeIndex ValidLieTypeIndex)

theorem valid_A {r : ℕ} {q : PrimePower} (hr : 1 ≤ r) (h1 : r = 1 → 4 ≤ q.card ∧
      q.card ≠ 4 ∧ q.card ≠ 5 ∧ q.card ≠ 9) (h23 : (r = 2 ∨ r = 3) → q.card ≠ 2) :
    (LieTypeIndex.A r q).Valid := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  refine ⟨⟨hr, fun h => (h1 h).1⟩, ?_⟩
  rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
  · obtain ⟨-, h4, h5, h9⟩ := h1 h
    rcases h' with h' | h' | h' <;> contradiction
  · exact h23 (Or.inl h) h'
  · exact h23 (Or.inr h) h'

theorem valid_twistedA {r : ℕ} {q : PrimePower} (hr : 2 ≤ r) (h2 : r = 2 → 3 ≤ q.card) :
    (LieTypeIndex.twistedA r q).Valid := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  exact ⟨⟨hr, h2⟩, id⟩

theorem five_le_pow {p e : ℕ} (hp : 3 < p) (hpr : p.Prime) (he : 1 ≤ e) : 5 ≤ p ^ e := by
  have h4 : p ≠ 4 := by
    rintro rfl
    exact absurd hpr (by decide)
  exact le_trans (show 5 ≤ p by omega) (Nat.le_self_pow (by omega) p)

theorem card_projSL_three_two : Nat.card (projSL 3 (GaloisField 2 1)) = 168 := by
  have hF : Nat.card (GaloisField 2 1) = 2 := by
    rw [GaloisField.card 2 1 (by norm_num)]; norm_num
  obtain ⟨ν⟩ := KFacts.nonempty_sl3_mulEquiv_projSL (F := GaloisField 2 1) (by rw [hF])
  rw [← Nat.card_congr ν.toEquiv, KFacts.card_sl_three_eq, hF]
  norm_num

theorem valid_B_of_three_le {r f : ℕ} (hr : 3 ≤ r) (hf : 1 ≤ f) :
    (LieTypeIndex.B r ⟨2, f, Nat.prime_two, hf⟩).Valid := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  exact ⟨⟨by omega, fun h => by omega⟩, fun h => by omega⟩

end CFSG.RankThree.PartTwo.Sec4.Ronan148L
