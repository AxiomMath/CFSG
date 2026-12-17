module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1J2CheckInputs
import CFSG.Certificates.Kernel.LocalQTPipeSound
import Certificates.Kernel.LocalQT.Pipe.C4050a
import Certificates.Kernel.LocalQT.Pipe.C4050e

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.KC.LQT.PP
open CFSG.KD.LQT.C4050
set_option maxRecDepth 100000

public theorem j2_treeValid : treeValid 4725 j2Data.par j2Data.gen := tree_sound 4725 parC genC hT

end CFSG.QuasithinUnique.Setup.X1

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.KC.LQT.PP
open CFSG.KD.LQT.C4050
set_option maxRecDepth 100000

public theorem j2_xsOK : xsOK 4725 j2Data.xs := xs_sound 4725 j2Data.xs hX

end CFSG.QuasithinUnique.Setup.X1

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.QuasithinUnique.K1.SporadicPerm
open CFSG.KC.LQT.PP
open CFSG.KD.LQT.C4050
set_option maxRecDepth 100000

public theorem j2_edgeOK :
    edgeOK 315 4725 (ptsOf (List.range 315) j2RG) j2Enum.1 j2Keys j2Data.ta
        j2Data.tb j2Data.Aa j2Data.Ab j2T j2U = true :=
  edge_sound (n := 315) (w := 9) (W := 13) (N := 4725) (by decide) (by decide) taC tbC taiC tbiC
    AaC AbC parC genC j2Data.prog j2Data.qp 7 100000 dR RL RF (TF 0) (TF 1) PRK GNK 15 315 hI hT
    hpt hgt hat hbt hE h0 h1 hPK hGK (by decide) E.all

end CFSG.QuasithinUnique.Setup.X1

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.KC.LQT.PP
open CFSG.KD.LQT.C4050
set_option maxRecDepth 100000

public theorem j2_invValid : invValid 315 j2Data.ta j2Data.tb j2Data.tai j2Data.tbi :=
  inv_sound (by decide) taC tbC taiC tbiC hI

end CFSG.QuasithinUnique.Setup.X1
