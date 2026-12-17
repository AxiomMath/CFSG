module

public import Init.Data.Char.Basic
import Init.Data.UInt.Lemmas

namespace CFSG.KC.LQT.W

public theorem _root_.CFSG.KD.LyS0.char_of_toNat {ch c : Char} (h : ch.toNat = c.toNat) : ch = c :=
  Char.ext (UInt32.toNat_inj.mp h)

end CFSG.KC.LQT.W
