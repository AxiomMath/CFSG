module

public import Certificates.Data.CFSGNative.Schreier.Check
public import Certificates.Data.CFSGNative.Th.Tables

public section

namespace CFSG.ComponentClassification.J2Cover

open CFSG.Sporadic.Th.Native CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

@[expose] def arrTable (n : Nat) (t : Array Nat) : Table :=
  Array.ofFn (n := n) fun i => UInt32.ofNat t[i.val]!

@[expose] def invoList (n : Nat) (t : Array Nat) : Bool :=
  (List.range n).all fun i => decide (t[i]! < n) && t[t[i]!]! == i

@[expose] def movesList (n : Nat) (t : Array Nat) : Bool :=
  (List.range n).any fun i => t[i]! != i

@[expose] def fixedCount (n : Nat) (t : Array Nat) : Nat :=
  (List.range n).countP fun i => t[i]! == i

@[expose] def chainTables (n : Nat) (S : Array (Array Nat)) (base : Array Nat) :
    List (List Table) :=
  let L := rawLevels n S base
  (List.range L.size).map fun i =>
    (List.range L[i]!.pts.size).map fun k => arrTable n L[i]!.tr[k]!

end CFSG.ComponentClassification.J2Cover

end

namespace CertificateChecks.KernelSpor.S16J2
open CFSG.Sporadic.Th.Native
set_option maxRecDepth 400000

public theorem all4 {p : Table → Bool} {a b c d : Table} (ha : p a = true) (hb : p b = true)
    (hc : p c = true) (hd : p d = true) : [a, b, c, d].all p = true := by
  simp [ha, hb, hc, hd]

end CertificateChecks.KernelSpor.S16J2
