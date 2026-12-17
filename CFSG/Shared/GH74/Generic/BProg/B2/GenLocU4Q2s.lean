module

public import CFSG.GH74.Generic.BProg.B2.GenLocU4Inner
import CFSG.GH74.Generic.BProg.B2.GenLocU4Q
import CFSG.GH74.Generic.BProg.B2.GenLocU4Q2s

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7Loc

public theorem su4QuatStmt
    (K : Type) [Field K] [Finite K] (p f : ℕ) :
    B2.GenLocU4Inner.Su4QuatStmt K p f :=
  B2.GenLocU4Q.su4QuatStmt B2.GenLocU4Q2.su4Q2Stmt_holds B2.GenLocU4Q2s.su4Q2SplitStmt_holds

end CFSG.GH74.Generic.BProg.B3.S3T2A7Loc
