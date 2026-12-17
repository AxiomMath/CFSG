module

public import Certificates.Data.Kernel.EaLat
import CFSG.Mathlib.Data.Nat.Init

namespace CFSG.KC.EaLat.F2

public theorem letN_eq (y : ℕ) (k : ℕ → ℕ) : letN y k = k y := by cases y <;> rfl

end CFSG.KC.EaLat.F2
