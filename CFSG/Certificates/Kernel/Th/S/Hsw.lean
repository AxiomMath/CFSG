module

import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.KC.Th.Hsw

@[expose] def R0 : Nat := nat_lit 8

@[expose] def R1 : Nat := nat_lit 2105352

@[expose] def R2 : Nat := nat_lit 4210696

@[expose] def R3 : Nat := nat_lit 6316040

@[expose] def R4 : Nat := nat_lit 8421384

@[expose] def R5 : Nat := nat_lit 9007336695791640

@[expose] def R6 : Nat := nat_lit 549764202512

@[expose] def R7 : Nat := nat_lit 18049858300551192

@[expose] def R8 : Nat := nat_lit 412860030992

@[expose] def R9 : Nat := nat_lit 550301081616

@[expose] def R10 : Nat := nat_lit 379861150186990828781604

@[expose] def R11 : Nat := nat_lit 550837960720

@[expose] def R12 : Nat := nat_lit 36134901510070296

@[expose] def R13 : Nat := nat_lit 14864922758369505035092286746089958391358148885347214417433038124682230752092288

@[expose] def R14 : Nat := nat_lit 11574427654092267548

@[expose] def R15 : Nat := nat_lit 2685448208

@[expose] def R16 : Nat := nat_lit 140126498832

@[expose] def R17 : Nat := nat_lit 277567549456

@[expose] def R18 : Nat := nat_lit 415007547408

@[expose] def R19 : Nat := nat_lit 49711787950253827771304284204

@[expose] def R20 : Nat := nat_lit 3233857548

@[expose] def R21 : Nat := nat_lit 3222327312

@[expose] def R22 : Nat := nat_lit 140663377936

@[expose] def R23 : Nat := nat_lit 278104428560

@[expose] def R24 : Nat := nat_lit 415545479184

@[expose] def R25 : Nat := nat_lit 552986529808

@[expose] def R26 : Nat := nat_lit 194273192497172

@[expose] def R27 : Nat := nat_lit 70076391440

@[expose] def R28 : Nat := nat_lit 3759206416

@[expose] def R29 : Nat := nat_lit 278641307664

@[expose] def R30 : Nat := nat_lit 553523408912

@[expose] def R31 : Nat := nat_lit 271257167245250452942512168

@[expose] def R32 : Nat := nat_lit 44604829275478111850293424172

@[expose] def R33 : Nat := nat_lit 386569819472268071397274898702559993490819020532207592223567972

@[expose] def R34 : Nat := nat_lit 828404461584

@[expose] def R35 : Nat := nat_lit 12726295237629699429917315338288

@[expose] def R36 : Nat := nat_lit 4439968462783173885984

@[expose] def R37 : Nat := nat_lit 21515152449372239675341074718137757691719563163025334360

@[expose] def R38 : Nat := nat_lit 38314052389765875671128416462824121887449374882782634839720699432134762003271901320302672782522115190191841460

@[expose] def list : List Nat := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38]

end CFSG.KC.Th.Hsw

end

#kc_select CFSG.KC.Th.Hsw sel R 39

namespace CFSG.KC.Th.Spec

public theorem srSel : ∀ k < 39, Hsw.sel k = Hsw.list.getD k 0 := by decide +kernel

end CFSG.KC.Th.Spec
