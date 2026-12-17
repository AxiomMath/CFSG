module

public import CFSG.LocalAnalysis.GLTheoremA.S4S.Inputs
import CFSG.Sporadic.Bridge.M12

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Yardstones.Md0ec50421ce4

public theorem nonempty_native_of_catalogIs {S : Type} [Group S] (h : catalogIs S isM12) :
    Nonempty (S ≃* ↥CFSG.Blueprint.NativeSporadic.M12) := by
  obtain ⟨i, hi, ⟨f⟩⟩ := h
  cases i with
  | cyclic p hp => exact (hi : False).elim
  | alternating n hn => exact (hi : False).elim
  | lie j => exact (hi : False).elim
  | sporadic s =>
    have hs : s = TauCeti.SporadicName.M12 := hi
    subst hs
    obtain ⟨b⟩ := CFSG.Sporadic.Bridge.M12.nonempty_mulEquiv
    exact ⟨f.trans b.symm⟩

end CFSG.LocalAnalysis.GLTheoremA
