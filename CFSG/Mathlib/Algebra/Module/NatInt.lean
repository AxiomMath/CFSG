module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.NatInt`

Lemmas about notions from `Mathlib.Algebra.Module.NatInt` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem a2idxW_smul_eq_of_sq {G X : Type*} [Group G] [MulAction G X] {u : G} {n : ℕ}
    (hn : Odd n) (hu : u ^ n = 1) {x : X} (h2 : (u * u) • x = x) : u • x = x := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (u * u) ^ m • x = x :=
    (MulAction.stabilizer G x).pow_mem (MulAction.mem_stabilizer_iff.2 h2) m
  have e : u ^ (2 * m + 1) = u * (u * u) ^ m := by rw [pow_succ', pow_mul, sq]
  have h := congrArg (fun g : G => g • x) hu
  simp only [e, mul_smul, hm, one_smul] at h
  exact h

end CFSG

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24

public theorem a2idxW_fix_of_pair {G X : Type*} [Group G] [MulAction G X] {u : G} {n : ℕ}
    (hn : Odd n) (hu : u ^ n = 1) {x y : X} (hx : u • x = x ∨ u • x = y)
    (hy : u • x = y → u • y = x) : u • x = x := by
  rcases hx with h | h
  · exact h
  · exact a2idxW_smul_eq_of_sq hn hu (by rw [mul_smul, h, hy h])

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24
