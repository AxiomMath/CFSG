module

public import CFSG.HardMathSupport.Timmesfeld.Tables.Census.TableL2
public import CFSG.HardMathSupport.Timmesfeld.Tables.Census.Odd3
public import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Models
public import CFSG.HardMathSupport.Timmesfeld.Tables.Census.Linear
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census

open CFSG.Assembly.LowTwoRank CFSG.Models CFSG.HardMathSupport.Timmesfeld.ComponentBalance

@[expose] def LieModelCensus : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (t : StatedLieTag) (n p f : ℕ), LieModel X t n p f →
    3 ∣ Nat.card X → ThreeTwoWitness X ∨ 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) ∨
      IsL2TwoPowOdd X ∨ IsU3TwoPowOdd X

theorem lieLocalCensus_of (h : LieModelCensus) : LieLocalCensus := by
  intro d _ h3
  obtain ⟨t, n, p, f, hm⟩ := Tables.Multiplier.exists_lieModel d
  exact h _ t n p f hm h3

theorem threeTwoWitness_of_psl {X : Type} [Group X] {n p f : ℕ}
    (h : StatedClassicalModel X .PSL n p f) (hn : 4 ≤ n ∨ (n = 3 ∧ p ≠ 2)) : ThreeTwoWitness X := by
  obtain ⟨⟨hp, -, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
  refine ThreeTwoWitness.of_mulEquiv e.symm ?_
  rcases hn with hn | ⟨rfl, hp2⟩
  · exact threeTwoWitness_psl hn
  · exact threeTwoWitness_psl_three_odd (LocalAnalysis.GLTheoremA.S267.Gen.neg_one_ne_one_of_card_pow hp hp2 hK)

theorem threeTwoWitness_of_psu {X : Type} [Group X] {n p f : ℕ}
    (h : StatedClassicalModel X .PSU n p f) (hn : 4 ≤ n ∨ (n = 3 ∧ p ≠ 2)) : ThreeTwoWitness X := by
  obtain ⟨⟨hp, hf, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
  have hq : p ^ f ≠ 0 := (pow_pos hp.pos f).ne'
  refine ThreeTwoWitness.of_mulEquiv e.symm ?_
  rcases hn with hn | ⟨rfl, hp2⟩
  · exact threeTwoWitness_psu hn hq
  · exact threeTwoWitness_psu_three_odd hq ((hp.odd_of_ne_two hp2).pow)
      (LocalAnalysis.GLTheoremA.S267.Gen.neg_one_ne_one_of_card_pow hp hp2 (m := 2 * f) (by rw [hK, ← pow_mul, mul_comm]))

end CFSG.HardMathSupport.Timmesfeld.Tables.Census
