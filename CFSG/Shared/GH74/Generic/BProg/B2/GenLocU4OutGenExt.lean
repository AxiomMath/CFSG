module

public import CFSG.GH74.Generic.BProg.B2.GenLocU4Fam
import CFSG.GH74.Generic.BProg.B2.GenLocU4OutAsm
import CFSG.GH74.Generic.BProg.B2.GenLocU4OutDa
import CFSG.GH74.Generic.BProg.B2.GenLocU4OutGenExt

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7Loc

public theorem su4OuterStmt
    (K : Type) [Field K] [Finite K] (p f : ℕ) :
    B2.GenLocU4Fam.Su4OuterStmt K p f :=
  fun hp hp2 hK hq {_} _ _ α hA hout hsect =>
    B2.GenLocU4OutAsm.gammaAct_su4_outer_of_classes (B2.GenLocU4Out.outSplitGen K p f)
      (B2.GenLocU4Out.outDbGen K p f) (B2.GenLocU4Out.outExtGen K p f)
      B2.GenLocU4OutDa.outDaGen_holds hp hp2 hK hq α hA hout hsect

end CFSG.GH74.Generic.BProg.B3.S3T2A7Loc
