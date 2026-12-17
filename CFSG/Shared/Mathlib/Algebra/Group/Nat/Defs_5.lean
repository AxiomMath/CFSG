module

public import Certificates.Data.Kernel.O8.SA
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CertificateChecks.KernelO8
open CFSG.KC.O8
set_option maxRecDepth 400000

public theorem ix13_eq (T i : Nat) : ix13 T i = T / 2 ^ (13 * i) % 8192 := CFSG.fld_eq_mod T (13 * i) 13

end CertificateChecks.KernelO8
