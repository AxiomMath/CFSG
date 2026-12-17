module

public import CFSG.Certificates.Kernel.DceLoops
public import CFSG.Certificates.Kernel.Th.S.DceS

namespace CFSG.KC.Th.Spec.Dce
open CFSG.KC.Th
open CFSG.KC.Th.DceS
open CFSG.Certificates.DceLoop
set_option exponentiation.threshold 700

public theorem runSorted_eq (get : ℕ → ℕ) (qb m : ℕ) (Cs : List ℕ) (S : ℕ) :
    DceS.runSorted get qb m Cs S = sortRun get qb m Cs S := rfl

end CFSG.KC.Th.Spec.Dce
