module

public import CFSG.Quasithin.Vol2.GoldschmidtF45RuModel
import Certificates.Kernel.TitsOct.GlueLam

namespace CertificateChecks.KernelTitsOct
open CFSG.KC.TitsOctK
open CFSG.KC.TitsOctSound
open CFSG.Quasithin
open CFSG.Quasithin.H13.F45Ru
set_option maxRecDepth 400000

public theorem deg : (∀ p : Fin 1755, (octGraph.neighborSet (Sum.inl p)).ncard = 5) ∧
    ∀ v : Fin 2925, (octGraph.neighborSet (Sum.inr v)).ncard = 3 := by
  refine ⟨fun p => ?_, fun v => ?_⟩
  · rw [ncard_nb, degK_eq]
    simp [vCode]
  · rw [ncard_nb, degK_eq]
    simp [vCode]

end CertificateChecks.KernelTitsOct
