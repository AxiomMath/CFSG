module

public import CFSG.Quasithin.H13.AS91Sec4TwoInputs
public import Certificates.Data.Kernel.HJ12K
import CFSG.Certificates.Kernel.HJ12KSound

namespace Certificates.Kernel.AS91K468
open CFSG.KC.Mat12P
open Certificates.Kernel.HJ12K
open CFSG.GF2Type.Smith1979.GammaU

public theorem okRowsV (X : ℕ) : Viol.okRows (unpackA X) = true := by
  rw [Viol.okRows, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  refine ⟨rfl, fun i hi => decide_eq_true ?_⟩
  exact unpackQ_lt4096 X _ (List.getElem_mem (by simpa [unpackA] using hi))

end Certificates.Kernel.AS91K468

namespace Certificates.Kernel.AS91K468
open Certificates.Kernel.HJ12K
open CFSG.Quasithin.H13.AS91.Two

public theorem gensS (gs : List ℕ) (h : gensOKQ gs = true) : gensOKb (gs.map unpackA) = true :=
  gensOKN_of gs h

end Certificates.Kernel.AS91K468
