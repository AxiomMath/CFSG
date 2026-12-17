module

public import CFSG.Open.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

public theorem ordG2_le {q : ℕ} (hq : 1 ≤ q) : ordG2 q ≤ q ^ (3 * 6) := by
  unfold ordG2
  calc q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 6 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_one_le_pow _ _
    _ = q ^ 14 := by ring
    _ ≤ q ^ (3 * 6) := Nat.pow_le_pow_right hq (by norm_num)

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

public theorem ordE7_le {q : ℕ} (hq : 1 ≤ q) : ordE7 q ≤ q ^ (3 * 63) := by
  unfold ordE7
  refine (Nat.div_le_self _ _).trans ?_
  calc q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) *
        (q ^ 6 - 1) * (q ^ 2 - 1)
      ≤ q ^ 63 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 10 * q ^ 8 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_one_le_pow _ _
    _ = q ^ 133 := by ring
    _ ≤ q ^ (3 * 63) := Nat.pow_le_pow_right hq (by norm_num)

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

public theorem ordE6_le {q : ℕ} (hq : 1 ≤ q) : ordE6 q ≤ q ^ (3 * 36) := by
  unfold ordE6
  refine (Nat.div_le_self _ _).trans ?_
  calc q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) * (q ^ 2 - 1)
      ≤ q ^ 36 * q ^ 12 * q ^ 9 * q ^ 8 * q ^ 6 * q ^ 5 * q ^ 2 := by
        gcongr <;> exact sub_one_le_pow _ _
    _ = q ^ 78 := by ring
    _ ≤ q ^ (3 * 36) := Nat.pow_le_pow_right hq (by norm_num)

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

set_option exponentiation.threshold 360 in
public theorem ordE8_le {q : ℕ} (hq : 1 ≤ q) : ordE8 q ≤ q ^ (3 * 120) := by
  unfold ordE8
  calc q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
        (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)
      ≤ q ^ 120 * q ^ 30 * q ^ 24 * q ^ 20 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 8 * q ^ 2 := by
        gcongr <;> exact sub_one_le_pow _ _
    _ = q ^ 248 := by ring
    _ ≤ q ^ (3 * 120) := Nat.pow_le_pow_right hq (by norm_num)

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
open CFSG.Open

public theorem ordF4_le {q : ℕ} (hq : 1 ≤ q) : ordF4 q ≤ q ^ (3 * 24) := by
  unfold ordF4
  calc q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
      ≤ q ^ 24 * q ^ 12 * q ^ 8 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_one_le_pow _ _
    _ = q ^ 52 := by ring
    _ ≤ q ^ (3 * 24) := Nat.pow_le_pow_right hq (by norm_num)

end CFSG.LocalAnalysis.GLTheoremB.Prop95IvFact
