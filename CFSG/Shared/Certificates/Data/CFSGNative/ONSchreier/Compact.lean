module

public import Certificates.Data.CFSGNative.ONSchreier.Compact

namespace CFSG.KS.PW
open CFSG.ONSchreier.Native

public theorem pwords_eq (n : Nat) (S Si : Array (Array Nat)) (ws : Array (List Int)) :
    pwords n S Si ws = ws.map (pword n S Si) := by
  unfold pwords
  simp

end CFSG.KS.PW
