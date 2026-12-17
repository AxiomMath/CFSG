module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8KBModel
public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87P85gSylModel
public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L34Cert
import Certificates.Kernel.Ivk8KBNorm.Final

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

open CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open CFSG.ComponentClassification.PSL3Four in
theorem kb813Model_thm :
    KB813Model := by
  obtain ⟨hcent, hfix⟩ := KS.Ivk8KBNorm.Final.cent_fix
  obtain ⟨z, hz⟩ := l34Facts
  obtain ⟨P, E, F, hPS, -, hFP, -, -, -, hF16, -, -, -, -, -, -, -, hFcomm, hFsq, -⟩ :=
    P85.exists_sylCfg_model
  exact ⟨⟨F, hFP.trans hPS, hF16, hFcomm, hFsq⟩, hcent, hz.exp27, hfix⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
