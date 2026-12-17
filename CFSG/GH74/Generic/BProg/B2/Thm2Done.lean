module

public import CFSG.GH74.Generic.BProg.B2.Thm2Unitary
public import CFSG.GH74.Generic.BProg.B2.GenLocU4Ext
public import CFSG.GH74.Generic.BProg.B2.GenLocU4Q
public import CFSG.GH74.Generic.BProg.B2.GenLocU4Q2s
public import CFSG.GH74.Generic.BProg.B2.GenLocU4OutAsm
public import CFSG.GH74.Generic.BProg.B2.GenLocU4OutGenExt
public import CFSG.GH74.Generic.BProg.B2.GenLocU4OutDa
import CFSG.Shared.GH74.Generic.BProg.B2.GenLocU4Ext
import CFSG.Shared.GH74.Generic.BProg.B2.GenLocU4OutGenExt
import CFSG.Shared.GH74.Generic.BProg.B2.GenLocU4Q2s

public section

namespace CFSG.GH74.Generic.BProg.B2

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.BProg CFSG.Blueprint Subgroup

section Done


theorem stage2Thm2C_proved
    : Stage2Thm2C :=
  stage2Thm2C_of_unitary_classes B3.S3T2A7Loc.su4ExtStmt B3.S3T2A7Loc.su4QuatStmt B3.S3T2A7Loc.su4OuterStmt

theorem stage2Thm2_proved
    : Stage2Thm2 :=
  stage2Thm2_of_C stage2Thm2C_proved

end Done

end CFSG.GH74.Generic.BProg.B2
