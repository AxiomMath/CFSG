module

public import CFSG.Sporadic.Fi23.Rigid
public import CFSG.Fischer.Polar.Facts
public import CFSG.Sporadic.Fi22.LH.Facts
import Certificates.Kernel.Fi23Nine.Glue
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SporadicPermutesPackage

public section

namespace CFSG.Sporadic.Fi23

open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

theorem fi23_index_nine_package :
    IndexNinePackage ↥J :=
  IndexNinePackage.of_inner (fun β => by
    obtain ⟨g, hg⟩ := fi23_complete CFSG.Fischer.polarFacts CFSG.Fischer.hyperovalFacts
      (CFSG.Sporadic.Fi22.fi22Facts CFSG.Fischer.polarFacts CFSG.Fischer.hyperovalFacts) β
    exact ⟨g, fun z => by rw [hg, MulAut.conj_apply]⟩) CertificateChecks.KernelFi23Nine.package744108

end CFSG.Sporadic.Fi23
