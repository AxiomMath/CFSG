module

public import CFSG.Sporadic.Schreier.Co3OrderCheckInputs
import CFSG.Certificates.Kernel.Spor.RawSiftK
import Certificates.Kernel.Sporadic.Co3.C

namespace CertificateChecks.KernelCo3Tw
open CFSG.Sporadic.Schreier.Co3
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem base_lt : ∀ p ∈ co3ChainBaseArr.toList, p < 276 := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
  have hbl := Orb.base_lt_of_levels CertificateChecks.KernelSpor.Co3C.binds
    CertificateChecks.KernelSpor.Co3C.hl
  have hsz : co3ChainBaseArr.size = 7 := CertificateChecks.KernelSpor.Co3C.binds.2.2.2.2.2.1
  have ht' : t < co3ChainBaseArr.size := by simpa using ht
  have h := hbl t (by rw [← hsz]; exact ht')
  rw [getElem!_pos co3ChainBaseArr t ht'] at h
  simpa using h

end CertificateChecks.KernelCo3Tw
