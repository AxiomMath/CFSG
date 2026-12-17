module

public import CFSG.Quasithin.Background.F918U0
import CFSG.Quasithin.Background.F918U1

namespace CFSG.Quasithin.D35Chk
set_option exponentiation.threshold 2048

public theorem testBit_full (c : ℕ) : full.testBit c = decide (c < 1024) := by
  unfold full
  rw [Nat.sub_eq, Nat.pow_eq]
  exact Nat.testBit_two_pow_sub_one 1024 c

end CFSG.Quasithin.D35Chk
