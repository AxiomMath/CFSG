module

public import CFSG.Sporadic.Fi23.Simple
public import Certificates.Data.CFSGNative.Fi23.Classes

namespace CFSG.Sporadic.Fi23
open Native
open CFSG.Sporadic.Th

public theorem wordG_dLetters : wordG genG dLetters = wordJ dWord := by
  unfold wordG dLetters wordJ
  rw [List.map_map]
  exact congrArg List.prod
    (List.map_congr_left fun x _ => by by_cases hx : x = 0 <;> simp [hx, genG])

end CFSG.Sporadic.Fi23
