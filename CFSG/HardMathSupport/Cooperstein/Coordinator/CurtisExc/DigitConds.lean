module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Mathlib.Data.Int.Init
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc

theorem sum_ne_two_pow {J' : Finset ℕ} (h2 : 2 ≤ J'.card) (c : ℕ) : ∑ i ∈ J', 2 ^ i ≠ 2 ^ c := by
  intro h
  have h1 : ∀ j ∈ J', j = c := by
    intro j hj
    have := testBit_sum_of_mem hj
    rw [h, Nat.testBit_two_pow] at this
    exact (by simpa using this : c = j).symm
  have : J'.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (h1 a ha).trans (h1 b hb).symm
  omega

theorem digit_conds {n : ℕ} (hn : 2 ≤ n) {J' : Finset ℕ} (hJ' : ∀ i ∈ J', i < n) {b : ℕ}
    (hb : b ∈ J') (h2 : 2 ≤ J'.card) (hlt : ∑ i ∈ J', 2 ^ i < 2 ^ n - 1)
    (hD3 : ∀ c < n, ∑ i ∈ J', 2 ^ i + 2 ^ c ≠ 2 ^ n - 1) :
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ)) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) - 2 ^ b) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) + 2 ^ b) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ 2 * ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) - 2 ^ b) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ 2 * ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) + 2 ^ b) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) - 2 ^ (b + 1)) ∧
    ¬ (((2 ^ n - 1 : ℕ) : ℤ) ∣ ((∑ i ∈ J', 2 ^ i : ℕ) : ℤ) + 2 ^ (b + 1)) := by
  set a : ℕ := ∑ i ∈ J', 2 ^ i with ha
  have hbn : b < n := hJ' b hb
  have hP1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  have hcast : (((2 ^ n - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hP1]; push_cast; ring
  rw [hcast]
  have e2 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  rw [e2]
  have hP4 : (4 : ℤ) ≤ 2 ^ n := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h' : ((2 : ℕ) ^ 2 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hPe : (2 : ℤ) ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 ^ m, by ring⟩
  have hB1 : (1 : ℤ) ≤ 2 ^ b := by exact_mod_cast Nat.one_le_two_pow
  have hB2 : 2 * (2 : ℤ) ^ b ≤ 2 ^ n := by
    have : 2 ^ (b + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hbn
    have h' : ((2 ^ (b + 1) : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'
    have e : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    linarith
  have hBp : (2 : ℤ) ^ b = 1 ∨ 2 ∣ (2 : ℤ) ^ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · left; simp [h0]
    · right
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      exact ⟨2 ^ m, by ring⟩
  have ha0 : (0 : ℤ) < a := by
    have := pair_le_sum h2 hb
    have h' : 0 < 2 ^ b := by positivity
    exact_mod_cast (by omega : 0 < a)
  have haM : (a : ℤ) < 2 ^ n - 1 := by
    have : (a : ℤ) < ((2 ^ n - 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rwa [hcast] at this
  have haB : (2 : ℤ) ^ b < a := by exact_mod_cast pair_le_sum h2 hb
  have hne : ∀ (x y : ℤ), (∀ c < n, (a : ℤ) + 2 ^ c ≠ 2 ^ n - 1) → True := fun _ _ _ => trivial
  have hD : ∀ c < n, (a : ℤ) + 2 ^ c ≠ 2 ^ n - 1 := by
    intro c hc h
    apply hD3 c hc
    have : ((a + 2 ^ c : ℕ) : ℤ) = ((2 ^ n - 1 : ℕ) : ℤ) := by rw [hcast]; push_cast; linarith
    exact_mod_cast this
  have hf : ∀ c : ℕ, (a : ℤ) ≠ 2 ^ c := by
    intro c h
    exact sum_ne_two_pow h2 c (by exact_mod_cast h)
  have hn1 : n - 1 < n := by omega
  have hP : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]; ring
  refine arith_conds ((2 : ℤ) ^ n) ((2 : ℤ) ^ b) a hP4 hPe hB1 hB2 hBp ha0 haM haB
    (hD b hbn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro h
    apply hD (n - 1) hn1
    rw [hP] at h ⊢
    linarith
  · rintro ⟨C, hC⟩ h
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hC; omega
      · omega
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    apply hD m (by omega)
    have : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [this] at h
    linarith
  · by_cases hb1 : b + 1 < n
    · have := hD (b + 1) hb1
      rwa [e2] at this
    · intro h
      have : b + 1 = n := by omega
      have h' : (2 : ℤ) * 2 ^ b = 2 ^ n := by rw [← this]; ring
      linarith
  · have := hD 0 (by omega)
    simpa using this
  · intro h
    apply hf (n - 1)
    rw [hP] at h
    linarith
  · intro h
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at h; omega
    · obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      apply hf m
      have : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [this] at h
      linarith
  · intro h
    apply hf (b + 1)
    rw [h]; ring
  · intro h
    apply hf 0
    simpa using h

theorem digit_D3 {n : ℕ} {J' : Finset ℕ} (hcard : J'.card + 2 ≤ n) :
    ∀ c < n, ∑ i ∈ J', 2 ^ i + 2 ^ c ≠ 2 ^ n - 1 := by
  intro c hc h
  have h1 := sum_range_two_pow n
  have h2 : ∑ i ∈ (Finset.range n).erase c, 2 ^ i + 2 ^ c = ∑ i ∈ Finset.range n, 2 ^ i :=
    Finset.sum_erase_add _ _ (Finset.mem_range.2 hc)
  have h3 : ∑ i ∈ J', 2 ^ i = ∑ i ∈ (Finset.range n).erase c, 2 ^ i := by omega
  have h4 : J' = (Finset.range n).erase c := Finset.equivBitIndices.symm.injective h3
  rw [h4, Finset.card_erase_of_mem (Finset.mem_range.2 hc), Finset.card_range] at hcard
  omega

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc


