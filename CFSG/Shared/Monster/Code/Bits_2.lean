module

public import CFSG.Monster.Code.Bits
public import Certificates.Data.CFSGNative.AS91.M24Todd

namespace CFSG.Quasithin.H13.AS91.M24G
open scoped Pointwise
open CFSG.Monster.Code

public theorem toddPopc_eq (k a : ℕ) : Native.toddPopc k a = popc k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [Native.toddPopc, popc, ih]

end CFSG.Quasithin.H13.AS91.M24G
