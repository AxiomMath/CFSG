module

public import Certificates.Kernel.Sporadic.Fi22.X2069Final
import Mathlib.Algebra.Order.Ring.Star

namespace CertificateChecks.KernelSpor.A54F22G
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Raw.Orb
open CertificateChecks.KernelSpor
set_option maxRecDepth 400000

public theorem prep_c {p q : ℕ} {g h : Equiv.Perm (Fin 3510)} (hp : PRep 3510 12 p g)
    (hq : PRep 3510 12 q h) : PRep 3510 12 (Fi22X.c p q) (g * h) :=
  prep_pcomp (by norm_num) hp hq

end CertificateChecks.KernelSpor.A54F22G
