module

public import CFSG.RankThree.PartTwo.Sec19.Item1923Defs
import CFSG.GroupTheory.PCore.OpenTransport
import CFSG.RankThree.PartOne.KC.LinearSubfieldPointwise
import CFSG.RankThree.PartOne.S15K.ProjSLBridge
import CFSG.RankThree.PartTwo.KFacts.KS14Orders
import CFSG.RankThree.PartTwo.Sec19.Hyp1921Basic
import CFSG.RankThree.PartTwo.Sec19.Item194Five

namespace CFSG.RankThree.PartTwo.Late

public theorem isSimpleGroup_of_isL3OddType {X : Type} [Group X] (hX : IsL3OddType X) :
    IsSimpleGroup X := by
  obtain ⟨n, -, ⟨e⟩⟩ := hX
  have hP := CFSG.RankThree.PartOne.KCLinearSubfield.isSimpleGroup_projectiveSL
    (K := GaloisField 2 n) (n := 3) (by norm_num)
  have := hP
  have h3 := (CFSG.RankThree.PartOne.S15K.projSLEquivProjectiveSL 3
    (GaloisField 2 n)).isSimpleGroup
  have := h3
  exact e.isSimpleGroup

end CFSG.RankThree.PartTwo.Late

namespace CFSG.RankThree.PartTwo.Late
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
open CFSG.RankThree.PartTwo.Sec19 (starIm IsList194 IsSmall194 IsTripleA6 IsProperParabolic Item194UsedWide3 Item316)

public theorem step1923_five_card_ne (n : ℕ) (hn : Odd n) :
    Nat.card (projSL 3 (GaloisField 2 n)) ≠ 1814400 := by
  intro h
  obtain ⟨m, rfl⟩ := hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : Nat.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) :=
    GaloisField.card 2 (2 * m + 1) (by omega)
  have hmul := CFSG.RankThree.PartTwo.KFacts.KS14.card_projSL_three_mul_gcd
    (GaloisField 2 (2 * m + 1))
  rw [hq, h] at hmul
  have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
    have h4 : 4 ^ m % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h2 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]; ring
    rw [h2]; omega
  have hg : Nat.gcd 3 (2 ^ (2 * m + 1) - 1) = 1 := by
    have hnd : ¬ 3 ∣ 2 ^ (2 * m + 1) - 1 := by omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd
  rw [hg, mul_one] at hmul
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num at hmul
  · have hq8 : 8 ≤ 2 ^ (2 * m + 1) :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (2 * m + 1) = q at hmul hq8
    have h2q : 64 ≤ q ^ 2 := by nlinarith
    have h3q : 512 ≤ q ^ 3 := by nlinarith
    have h1' : 63 ≤ q ^ 2 - 1 := by omega
    have h2' : 511 ≤ q ^ 3 - 1 := by omega
    have key := Nat.mul_le_mul h3q (Nat.mul_le_mul h1' h2')
    linarith

end CFSG.RankThree.PartTwo.Late
