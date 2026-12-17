module

public import CFSG.LocalAnalysis.ComponentClassification.HSFLitAlternating
public import CFSG.LocalAnalysis.ComponentClassification.UFrontierCoreBranches
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.ComponentClassification.HSFLit

open CFSG Subgroup Blueprint Assembly.LowTwoRank

theorem oddLieType_of_gen4
    (hGH : UFrontier.GH74ModelsInput)
    (hEven : ∀ (Y : Type) [Group Y] [Finite Y], (LieModel Y .PSL 2 2 3 ∨ LieModel Y .PSL 2 2 4 ∨
      LieModel Y .PSL 3 2 2 ∨ LieModel Y .twistedB2 0 2 3) → ∀ y : Y, orderOf y = 2 → Excluded y)
    (hSpor : ∀ s : TauCeti.SporadicName, (s = .M12 ∨ s = .M22 ∨ s = .M23 ∨ s = .J1 ∨ s = .J2 ∨
      s = .J3 ∨ s = .McL ∨ s = .Ly) →
      ∀ y : NativeSporadic.Carrier s, orderOf y = 2 → Excluded y)
    {X : Type} [Group X] [Finite X] [IsSimpleGroup X] (hnonab : ∃ a b : X, a * b ≠ b * a)
    {t : X} {L : Subgroup X} (h : Config t L)
    (hsect : ∀ P : Subgroup X, IsPGroup 2 P →
      ∃ s : Finset X, s.card ≤ 4 ∧ closure (s : Set X) = P) :
    OddLieType X := by
  have hspor : ∀ s : TauCeti.SporadicName, (s = .M12 ∨ s = .M22 ∨ s = .M23 ∨ s = .J1 ∨
      s = .J2 ∨ s = .J3 ∨ s = .McL ∨ s = .Ly) → NativeSporadic.IsSporadic X s → False := by
    intro s hs hX
    obtain ⟨e⟩ := hX
    have : Finite (NativeSporadic.Carrier s) := Finite.of_equiv X e.toEquiv
    have he : orderOf (e t) = 2 := by rw [MulEquiv.orderOf_eq, h.orderOf_eq]
    exact h.false_of_excluded ((hSpor s hs (e t) he).of_mulEquiv e)
  rcases hGH X hnonab h.three_le_twoRank hsect with ⟨p, f, hp, hp2, hf, h1⟩ |
    ⟨p, f, hp, hp2, hf, h1⟩ | ⟨f, h1⟩ | ⟨p, f, hp, hp2, hf, -, h1⟩ | ⟨p, f, hp, hp2, hf, -, h1⟩ |
    ⟨p, f, hp, hf, hm, h1⟩ | ⟨p, f, hp, hf, hm, h1⟩ | h1 | ⟨n, hn, hn', h1⟩ | h1
  · rcases h1 with h1 | h1
    · exact OddStandard.oddLieType_of_lieModel_odd h1 hp hp2 (by decide)
    · exact OddStandard.oddLieType_of_lieModel_odd h1 hp hp2 (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 hp hp2 (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 Nat.prime_three (by norm_num) (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 hp hp2 (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 hp hp2 (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 hp (ne_two_of_pow_mod_four hf (Or.inl hm)) (by decide)
  · exact OddStandard.oddLieType_of_lieModel_odd h1 hp (ne_two_of_pow_mod_four hf (Or.inr hm)) (by decide)
  · exact (h.false_of_excluded (hEven X h1 t h.orderOf_eq)).elim
  · obtain ⟨e⟩ := h1
    exact (h.false_of_mulEquiv_alternating e).elim
  · exfalso
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hspor _ (Or.inl rfl) h1
    · exact hspor _ (Or.inr (Or.inl rfl)) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inl rfl))) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h1
    · exact hspor _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) h1

end CFSG.ComponentClassification.HSFLit
