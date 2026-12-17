module

public import CFSG.F3.Spec
public import Certificates.Data.CFSGNative.Fi22Pinned.Forms

namespace CFSG.KS.F3152
open CFSG.F3.Native
open CFSG.Monster.B.Fischer.Native

public theorem formRows_wf (b : ByteArray) (off : Nat) : RowsWF (formRows b off) := by
  intro i
  by_cases hi : i < 77
  · unfold formRows
    rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi), Array.getElem_ofFn]
    exact V.wf_ofFn _ _
  · rw [getElem!_neg _ i (by rw [formRows_size]; exact hi)]
    exact V.wf_zero

end CFSG.KS.F3152
