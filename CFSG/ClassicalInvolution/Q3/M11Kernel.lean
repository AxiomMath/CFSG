module

public import CFSG.ClassicalInvolution.Q3.Closing
public import CFSG.Sporadic.Mathieu.M11
import Certificates.Certificate3120
import all Init.Data.Array.Basic
import all Init.Data.Nat.Fold
import all Init.Data.Range.Basic

public section

namespace CFSG.ClassicalInvolution.Q3

open CFSG.Blueprint CFSG.Sporadic.Mathieu CFSG.Sporadic.Mathieu.Native

theorem isSimpleGroup_m11_kernel : IsSimpleGroup NativeSporadic.M11 :=
  isSimpleGroup_of_check CFSG.Sporadic.Mathieu.m11_hyp (by decide) (by norm_num) (by norm_num [m11Data])
    (by norm_num [m11Data]) (by norm_num [m11Data]) (by decide) (by decide)

end CFSG.ClassicalInvolution.Q3
