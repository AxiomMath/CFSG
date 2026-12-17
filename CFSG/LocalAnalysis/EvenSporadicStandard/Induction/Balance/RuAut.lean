module

public import CFSG.Sporadic.Schreier.RuAutInner
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.EvenSporadicStandard.Induction.Balance

open CFSG.Blueprint.NativeSporadic

@[expose] def RuAutInner : Prop := ∀ φ : MulAut (Carrier .Ru), ∃ g, φ = MulAut.conj g

theorem ruAutInner :
    RuAutInner := by
  have e : Carrier .Ru ≃* CFSG.Sporadic.RuSchreier.ruP := CFSG.Sporadic.RuSchreier.ruEquivP
  exact allInner_of_mulEquiv e CFSG.Sporadic.RuSchreier.mulAut_inner

end CFSG.EvenSporadicStandard.Induction.Balance
