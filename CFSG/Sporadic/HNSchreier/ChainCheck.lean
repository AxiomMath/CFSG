module

public import Certificates.Data.CFSGNative.ONSchreier.Vectors
public meta import Certificates.Data.CFSGNative.ONSchreier.Vectors
public import CFSG.Sporadic.HNSchreier.ChainCheckInputs
public import Certificates.Certificate2096

public section

namespace CFSG.Sporadic.HNSchreier.Native

open CFSG.ONSchreier.Native CFSG.Sporadic.F5.Native

@[irreducible, expose] def hnStrongArrs : Array (Array Nat) := strongOf (hnsData.orbit ())

theorem hnStrongArrs_eq : hnStrongArrs = strongOf (hnsData.orbit ()) := by
  unfold hnStrongArrs; rfl

end CFSG.Sporadic.HNSchreier.Native
