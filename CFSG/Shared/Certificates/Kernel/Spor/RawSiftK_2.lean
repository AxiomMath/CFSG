module

public import Certificates.Data.Kernel.Misc.CentSrch
import CFSG.Certificates.Kernel.Spor.BaseSep
import CFSG.Certificates.Kernel.Spor.RawSiftK
import CFSG.Mathlib.Data.Nat.Init

namespace CFSG.KC.CentHead
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KC.CentSrch

public theorem invW_succ (w m : ℕ) (TRI : ℕ → ℕ) (W j a : ℕ) :
    invW w m TRI W (j + 1) a = pg w m (TRI (wAt W j)) (invW w m TRI W j a) :=
  QMdlK.strictN_q _ _

end CFSG.KC.CentHead

namespace CFSG.KC.CentHead
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KC.CentSrch

public theorem fwdW_succ (w m : ℕ) (TR : ℕ → ℕ) (W j z : ℕ) :
    fwdW w m TR W (j + 1) z = fwdW w m TR W j (pg w m (TR (wAt W j)) z) :=
  QMdlK.strictN_q _ _

end CFSG.KC.CentHead

namespace CFSG.KC.CentHead
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.CentSrch

public theorem dAt_eq {n w DP J q : ℕ} (hq : q < n) :
    dAt n w (mask w) DP J q =
      pg w (mask w) (Nat.land (Nat.shiftRight DP (Nat.mul (Nat.mul n w) J)) (mask (Nat.mul n w)))
        q := by
  unfold dAt
  rw [Orb.pg_eq, Orb.pg_eq, Orb.fld_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < w
  · have h1 : i + w * q < Nat.mul n w := by
      change i + w * q < n * w
      nlinarith
    simp only [hi, decide_true, Bool.true_and, h1]
    congr 1
    change i + w * (n * J + q) = i + w * q + n * w * J
    ring
  · simp [hi]

end CFSG.KC.CentHead
