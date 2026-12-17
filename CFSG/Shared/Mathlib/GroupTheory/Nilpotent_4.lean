module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.Algebra.Ring.MinimalAxioms

namespace CFSG.HardMathSupport.Curtis.Coordinator.SeitzTower

public theorem neg_pow_eq_one_iff_dvd_sub (p N ℓ f : ℕ) [Fact p.Prime] :
    (-((ℓ : ZMod p) ^ f)) ^ N = 1 ↔ (p : ℤ) ∣ ((ℓ ^ f : ℕ) : ℤ) ^ N - (-1) ^ N := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact neg_pow_eq_one_iff_sub _ N

end CFSG.HardMathSupport.Curtis.Coordinator.SeitzTower
