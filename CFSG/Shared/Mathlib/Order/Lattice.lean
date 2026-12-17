module

public import Certificates.Data.CFSGNative.YGroups.ExactCheck
import CFSG.Certificates.Kernel.Spor.DecLinesRead
import Mathlib.Data.Char
import Mathlib.Order.Lattice

namespace CertificateChecks.Batch8071

public theorem textLines_nl (cs : List Char) :
    CFSG.YGroups.ModelNative.textLines (String.ofList ('\n' :: cs)) =
      CFSG.YGroups.ModelNative.textLines (String.ofList cs) := by
  rw [CFSG.KS.DecLines.textLines_ofList, CFSG.KS.DecLines.textLines_ofList,
    List.splitOnP_cons_eq_ite_modifyHead]
  simp

end CertificateChecks.Batch8071

namespace CertificateChecks.TitsStrong8077

public theorem textLines_zero (cs : List Char) :
    CFSG.YGroups.ModelNative.textLines (String.ofList ('0' :: '\n' :: cs)) =
      "0" :: CFSG.YGroups.ModelNative.textLines (String.ofList cs) := by
  rw [CFSG.KS.DecLines.textLines_ofList, CFSG.KS.DecLines.textLines_ofList,
    List.splitOnP_cons_eq_ite_modifyHead, List.splitOnP_cons_eq_ite_modifyHead]
  simp

end CertificateChecks.TitsStrong8077
