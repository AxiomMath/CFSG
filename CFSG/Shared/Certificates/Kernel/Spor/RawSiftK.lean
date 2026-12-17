module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Certificates.Data.CFSGNative.PSL3Four.Basic
import CFSG.Certificates.Kernel.Spor.RawSiftK

namespace CFSG.KS.PEnum
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.PSL3Four.Native

public theorem idTab_unpack {n w : Nat} (hn : szOK n w = true) : idTab n = unpack n w (pidn n w) := by
  obtain ⟨h1, h2⟩ := CFSG.KS.Raw.Orb.szOK_facts hn
  apply Array.ext
  · simp [idTab, unpack]
  · intro i hi _
    have hi' : i < n := by simpa [idTab] using hi
    rw [← getElem!_pos _ i hi,
      ← getElem!_pos (unpack n w (pidn n w)) i (by simpa [unpack] using hi'),
      SporSch.unpack_getT hi', CFSG.KS.PF.pg_pidn h1 h2 hi', getElem!_pos _ i hi]
    simp [idTab]

end CFSG.KS.PEnum
