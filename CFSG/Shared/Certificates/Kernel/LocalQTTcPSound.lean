module

public import CFSG.Certificates.Kernel.LocalQTTcPSound
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L246B42RuCheckInputs
public import Certificates.Kernel.SporSch.Ru.Gens

namespace CFSG.KD.W4E.RuE25
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.LQT.TC
open CFSG.QuasithinUnique.Bridge.RuExcl
open CFSG.Sporadic.RuSchreier
open CertificateChecks.KernelSporSch.RuG
set_option maxRecDepth 400000

public theorem gens_eq : [ruA0P, ruA1P] = unpackP 4060 12 [A0, A1] [A0I, A1I] := by
  unfold ruA0P ruA1P
  rw [(inv_of a0_eq pA0).1, (inv_of a1_eq pA1).1, a0_eq, a1_eq]
  rfl

end CFSG.KD.W4E.RuE25
