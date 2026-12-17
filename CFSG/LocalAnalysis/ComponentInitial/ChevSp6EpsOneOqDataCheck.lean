module

import Certificates.Kernel.Misc.Sp6Bridge
public import CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOneOqDataSylow
public import Mathlib.Data.Nat.Bitwise

public section

namespace CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne

theorem pCheck_false : pCheck false = true :=
  KD.Misc.Sp6.facts.1

theorem pCheck_true : pCheck true = true :=
  KD.Misc.Sp6.facts.2.1

theorem eaCheck_false : eaCheck false = true :=
  KD.Misc.Sp6.facts.2.2.1

theorem eaCheck_true : eaCheck true = true :=
  KD.Misc.Sp6.facts.2.2.2.1

theorem boundCheck_false : boundCheck false = true :=
  KD.Misc.Sp6.facts.2.2.2.2.1

theorem boundCheck_true : boundCheck true = true :=
  KD.Misc.Sp6.facts.2.2.2.2.2

theorem sylowChecks (u : Bool) :
    pCheck u = true ∧ eaCheck u = true ∧ boundCheck u = true := by
  cases u
  exacts [⟨pCheck_false, eaCheck_false, boundCheck_false⟩,
    ⟨pCheck_true, eaCheck_true, boundCheck_true⟩]

end CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
