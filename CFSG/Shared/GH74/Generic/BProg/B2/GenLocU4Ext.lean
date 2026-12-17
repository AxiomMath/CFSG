module

public import CFSG.GH74.Generic.BProg.B2.GenLocU4Inner
import CFSG.GH74.Generic.BProg.B2.GenLocU4Ext

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7Loc

public theorem su4ExtStmt (K : Type) [Field K] [Finite K] (p f : ℕ) :
    B2.GenLocU4Inner.Su4ExtStmt K p f :=
  fun hp hp2 hK hq {_} _ _ α hA ρ hU hρ hab a₀ c hc hsq =>
    B2.GenLocU4Ext.gammaAct_su4_ext hp hp2 hK hq α hA ρ hU hρ hab a₀ c hc hsq

end CFSG.GH74.Generic.BProg.B3.S3T2A7Loc
