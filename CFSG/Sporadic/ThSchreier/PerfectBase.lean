
module

public import CFSG.Certificates.ExtraspecialNormalForm
public import CFSG.Sporadic.Th.Max3.QuotientBase

@[expose] public section

namespace CFSG.Sporadic.ThSchreier

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Certificates
open scoped commutatorElement

theorem aPerm_mul_bPerm_ne : aPerm * bPerm ≠ bPerm * aPerm := by decide

end CFSG.Sporadic.ThSchreier
