module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1TightFinInputs
import CFSG.Mathlib.Data.Bool.Basic

namespace CFSG.KC.LQT.T
open CFSG.QuasithinUnique.Setup.X1.Tight

public theorem app5_lt {f : ℕ → ℕ} (hf : ∀ j < 5, f j < 32) (n : ℕ) : app5 f n < 32 := by
  have x : ∀ {a b : ℕ}, a < 32 → b < 32 → a ^^^ b < 32 := fun ha hb =>
    Nat.xor_lt_two_pow (n := 5) ha hb
  unfold app5
  exact x (x (x (x (lt_32_ite _ (hf 0 (by omega))) (lt_32_ite _ (hf 1 (by omega))))
    (lt_32_ite _ (hf 2 (by omega)))) (lt_32_ite _ (hf 3 (by omega)))) (lt_32_ite _ (hf 4 (by omega)))

end CFSG.KC.LQT.T
