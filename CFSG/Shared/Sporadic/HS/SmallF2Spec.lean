module

public import CFSG.Sporadic.HS.SmallF2Spec
public import Certificates.Data.CFSGNative.Co1Schreier.Base

namespace CFSG.Sporadic.Co1Patterson
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Co1Schreier.Native
open Matrix

public theorem rowsMatrix_add (X Y : Rows) :
    rowsMatrix 24 (add X Y) = rowsMatrix 24 X + rowsMatrix 24 Y := by
  ext i j
  rw [Matrix.add_apply, rowsMatrix_apply, rowsMatrix_apply, rowsMatrix_apply]
  unfold CFSG.Sporadic.Co1Schreier.Native.add
  rw [Array.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.getD_some]
  rw [toVecD_xor, Pi.add_apply]

end CFSG.Sporadic.Co1Patterson
