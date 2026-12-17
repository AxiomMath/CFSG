module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.IntervalCases

namespace CFSG.Quasithin.HSType.Pauli2

public theorem vec_add_self : ∀ u : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2, u + u = 0 := by
  decide

end CFSG.Quasithin.HSType.Pauli2

namespace CFSG

public theorem zmodTwo_cases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  decide

end CFSG

namespace CFSG

public theorem m3_sq : ∀ a : Multiplicative (ZMod 3), a * a = 1 → a = 1 := by decide

end CFSG

namespace CFSG

public theorem m3_ne_one : ∀ a : Multiplicative (ZMod 3), a ≠ 1 →
    a = Multiplicative.ofAdd 1 ∨ a = Multiplicative.ofAdd 2 := by
  decide

end CFSG

namespace CFSG

public lemma z2_mul_self (x : Multiplicative (ZMod 2)) : x * x = 1 :=
  CharTwo.add_self_eq_zero x.toAdd

end CFSG

namespace CFSG.KC.FrameE78

public theorem cast_eq_zero_iff {k : ℕ} (hk : k < 3) : (k : ZMod 3) = 0 ↔ k = 0 := by
  interval_cases k <;> decide

end CFSG.KC.FrameE78

namespace CFSG

public theorem eq_ofAdd_one_of_ne_one : ∀ q : Multiplicative (ZMod 2), q ≠ 1 →
    q = Multiplicative.ofAdd 1 := by
  decide

end CFSG

namespace CFSG

public theorem zpow_val_add {G : Type*} [Group G] {v : G} (hv : v * v = 1) (x y : ZMod 2) :
    v ^ (x + y).val = v ^ x.val * v ^ y.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [ZMod.val_add]
  generalize x.val = a at *
  generalize y.val = b at *
  interval_cases a <;> interval_cases b <;> simp [hv]

end CFSG
