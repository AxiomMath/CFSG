module

public import CFSG.Quasithin.Vol2.Ch12Sec7ModData2
import Mathlib.Data.List.GetD

namespace CFSG.Quasithin.H13.I1277
open CFSG.Quasithin.H13.S127.Mod

public theorem getD_idxOf {l : List B6} {B : B6} (hB : B ∈ l) : l.getD (l.idxOf B) B6.id = B := by
  have hlt : l.idxOf B < l.length := List.idxOf_lt_length_iff.2 hB
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

end CFSG.Quasithin.H13.I1277
