module

public import CFSG.Quasithin.Vol2.GoldschmidtF45RuModel
import Certificates.Kernel.TitsOct.GlueLam
import CFSG.Shared.Certificates.Kernel.TitsOct.GlueLam

public section

namespace Certificates

open CertificateChecks

end Certificates

end

namespace CertificateChecks.KernelTitsOct
open CFSG.Quasithin
open CFSG.Quasithin.H13.F45Ru
set_option maxRecDepth 400000

public theorem facts7340 : (∀ p : Fin 1755, (octGraph.neighborSet (Sum.inl p)).ncard = 5) ∧
    (∀ v : Fin 2925, (octGraph.neighborSet (Sum.inr v)).ncard = 3) ∧
    {p : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl p) = 2}.ncard = 10 ∧
    {p : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl p) = 4}.ncard = 80 ∧
    {p : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl p) = 6}.ncard = 640 ∧
    {p : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl p) = 8}.ncard = 1024 :=
  ⟨deg.1, deg.2, cnt_eq cnt2, cnt_eq cnt4, cnt_eq cnt6, cnt_eq cnt8⟩

end CertificateChecks.KernelTitsOct
