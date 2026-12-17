module

public import CFSG.Sporadic.ThSchreier.PlaneSepDataInputs
import Certificates.Kernel.SporSch.Th.PlaneText

namespace CertificateChecks.KernelSporSch.ThPlane
open CFSG.Sporadic.ThSchreier
open CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.ThCent
set_option maxRecDepth 400000

public theorem facts2319 : sepFNats.length = 248 ∧ (∀ n ∈ sepFNats, n < 2 ^ 248) ∧
    sepWords.length = 124 ∧ (∀ w ∈ sepWords, ∀ l ∈ w, l = 1 ∨ l = 2) ∧
    sepRowNats.length = 248 ∧ (∀ n ∈ sepRowNats, n < 2 ^ 248) ∧ sepWords.getD 0 [] = [] := by
  rw [ThSF.eq, ThSR.eq, ThSW.eq, sw_eq]
  exact ⟨(scan0 sSF).1, (scan0 sSF).2, kW.1, kW.2.1, (scan0 sSR).1, (scan0 sSR).2, kW.2.2⟩

end CertificateChecks.KernelSporSch.ThPlane
