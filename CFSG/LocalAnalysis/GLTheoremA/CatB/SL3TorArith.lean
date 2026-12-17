module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.Measurability.Init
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
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.SL3Tor

theorem su_sl_false {q N : ℕ} (_hq : 2 ≤ q) (hN : 4 ≤ N) (hqm : q % 3 = 2) (hNm : N % 3 = 1)
    (h : q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) = N ^ 3 * ((N ^ 2 - 1) * (N ^ 3 - 1))) : False := by
  have hne : q ≠ N := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hA := ordSU3_mono (show q ≤ M by omega)
    have hB := A_lt_B_succ (show 2 ≤ M by omega)
    linarith
  · have hA := ordSU3_mono (show N ≤ q by omega)
    have hB := A_gt_B (show 2 ≤ N by omega)
    linarith

end CFSG.LocalAnalysis.GLTheoremA.CatB.SL3Tor
