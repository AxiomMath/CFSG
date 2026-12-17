module

public import CFSG.Quasithin.Recognition.RuRank3Tits13Inputs
public import Certificates.Kernel.Sporadic.Tits.Words2264
import Certificates.Kernel.Sporadic.Tits.GroupT2264

namespace CertificateChecks.KernelMisc.E7043
open CFSG
open CFSG.Quasithin
open CFSG.Quasithin.RuRank3
open CFSG.Sporadic.Schreier.Tits
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Certificates
open CFSG.Certificates.Native
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelSpor.Tits2264
set_option maxRecDepth 400000

public theorem inA_of_mem {P : Nat} (hP : permC P = true)
    (hm : permOfArr 1755 (unpack 1755 11 P) ∈ titsA) : inTitsA (unpack 1755 11 P) = true := by
  rw [← titsQA_original] at hm
  exact (siftA_iff_mem_ofArrays (n := 1755) (hn := by norm_num) (hk := by
      rw [titsAmbientArrs_size]; norm_num) (hb := by decide) (chunks := 4)
    Certificates.certificate2264.2.2.2.2.2.1 (by norm_num) Certificates.certificate2264.2.2.2.2.2.2.2.2.1
    (rep_of hP).1).2 hm

end CertificateChecks.KernelMisc.E7043
