module

public import CFSG.Certificates.Kernel.J2FiveSound
public import CFSG.Certificates.Kernel.Spor.RawDefs
public import CFSG.Monster.B.Co2.PermArr

namespace CFSG.KD.J2Five

public theorem prep_of_arr {p : ℕ} {g : Equiv.Perm (Fin 315)}
    (h : CFSG.Monster.B.Co2.Rep 315 (CFSG.KS.Raw.unpack 315 9 p) g) : PRep p g := by
  intro q hq
  have e := h ⟨q, hq⟩
  rw [KS.SporSch.unpack_getT hq] at e
  exact e

end CFSG.KD.J2Five
