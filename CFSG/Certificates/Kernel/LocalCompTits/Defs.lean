module

public import Certificates.Data.CFSGNative.Th.Tables
public import Certificates.Data.Kernel.Spor.Chain

public section

namespace CFSG.KC.LocalComp.Tits

open CFSG.KC.Enum CFSG.KS CFSG.Sporadic.Th.Native

@[expose] noncomputable def tabP (N P : Nat) : Table :=
  Array.ofFn (n := N) fun i => UInt32.ofNat (pg 11 (mask 11) P i.val)

end CFSG.KC.LocalComp.Tits

end

namespace CFSG.KC.LocalComp.TitsSound.Chain
open CFSG.KC.Enum
open CFSG.KS
open CFSG.Sporadic.Th.Native
open CFSG.KC.LocalComp.Tits

public theorem tabP_get {N P i : Nat} (hi : i < N) :
    (tabP N P)[i]! = UInt32.ofNat (pg 11 (mask 11) P i) := by
  unfold tabP
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]

end CFSG.KC.LocalComp.TitsSound.Chain
