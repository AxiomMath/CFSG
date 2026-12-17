module

public import Certificates.Data.Kernel.SporSch.RuOrbK
public import Certificates.Data.Kernel.SporSch.RuEnumK
public import CFSG.Certificates.Kernel.Spor.Loops
public import CFSG.Sporadic.Schreier.RuArrays
import CFSG.Certificates.Kernel.SporSch.RuOrbKS
public import CFSG.Certificates.Kernel.Spor.RawDefs

public section

namespace CFSG.KS.SporSch

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.RuInv CFSG.Sporadic.RuSchreier
  CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native

theorem posK_ptPos {n m w F POS : Nat} (h : posK n m w F POS = true) :
    ptPosOK n (unpack m w F) (unpack n w POS) = true := by
  obtain ⟨h1, _⟩ := (bAnd_iff _ _).1 h
  unfold ptPosOK
  rw [allLt_iff]
  intro i hi
  have hi' : i < m := by simpa [unpack] using hi
  have hc := allN_spec h1 i hi'
  have e : ∀ (y : Nat) (k : Nat → Bool), strictB y k = k y := fun y k => by cases y <;> rfl
  rw [e] at hc
  obtain ⟨ha, hb⟩ := (bAnd_iff _ _).1 hc
  have hx : pg w (mask w) F i < n := by simpa [Nat.blt_eq] using ha
  rw [unpack_getT hi', unpack_getT hx]
  simp [hx, Nat.eq_of_beq_eq_true hb]

end CFSG.KS.SporSch

end
