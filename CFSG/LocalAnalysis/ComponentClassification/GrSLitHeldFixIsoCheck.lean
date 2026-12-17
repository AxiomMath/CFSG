module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixGraph
public import CFSG.Sporadic.SmallOddCore.HeLocalCheck
public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourCertificate
public meta import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixGraph
public meta import CFSG.Sporadic.SmallOddCore.HeLocalCheck
public meta import CFSG.Sporadic.SmallOddCore.ClassSimple
public meta import Certificates.Data.CFSGNative.PSL3Four.Basic
public meta import Certificates.Data.CFSGNative.PSL3Four.Certificate
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixIsoCheckInputs

public section

namespace CFSG.ComponentClassification.GrSLit.HeldFix

open CFSG.PSL3Four.Native CFSG.Sporadic.SmallOddCore

theorem heldFix_words_lt : (∀ i < 3, ∀ j ∈ heldFixXWords.getD i [], j < 5) ∧
    ∀ j < 5, ∀ i ∈ heldFixSWords.getD j [], i < 3 := by
  decide

end CFSG.ComponentClassification.GrSLit.HeldFix
