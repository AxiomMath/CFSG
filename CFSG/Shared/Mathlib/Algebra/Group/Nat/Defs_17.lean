module

public import CFSG.Certificates.Kernel.McL.Sub
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.Certificates.McLS
open CFSG.KC

public theorem pget_lt' (p i : ℕ) : McL.pget p i < 64 := by
  change Nat.land (Nat.shiftRight p (Nat.mul 6 i)) 63 < 64
  rw [land_lit _ 6 63 (by norm_num)]
  omega

end CFSG.Certificates.McLS

namespace CFSG.Certificates.McLLab
open CFSG.KC

public theorem pn_lt (v : ℕ) : McL.Sub.pn v < 65536 := by
  change Nat.land v 65535 < 65536
  rw [land_lit _ 16 65535 (by norm_num)]
  omega

end CFSG.Certificates.McLLab
