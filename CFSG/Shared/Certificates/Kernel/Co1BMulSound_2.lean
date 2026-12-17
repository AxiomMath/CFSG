module

public import CFSG.Certificates.Kernel.Co1F2Sound
public import Certificates.Data.CFSGNative.SectionRank.F2
import CFSG.Certificates.Kernel.Co1BMulSound

namespace CFSG.KC.OpsF2K
open CFSG.KC.M1F2
open CFSG.SectionRank.Native
open CFSG.KC.Co1F2 (unpackR bind_sound)
open CFSG.KC.F2W (mulRows_unpackR vecMulN_unpackR vmF_lt)

public theorem unpackR_mulF (d X Y : Nat) :
    unpackR d (mulF d X Y) = (ops2 d).mul (unpackR d X) (unpackR d Y) :=
  (mulRows_unpackR d X Y).symm

end CFSG.KC.OpsF2K

namespace CFSG.KC.OpsF2K
open CFSG.KC.M1F2
open CFSG.SectionRank.Native
open CFSG.KC.Co1F2 (unpackR bind_sound)
open CFSG.KC.F2W (mulRows_unpackR vecMulN_unpackR vmF_lt)

public theorem vmul_unpackR (d X v : Nat) : (ops2 d).vmul v (unpackR d X) = vmF d X v :=
  vecMulN_unpackR d X v

end CFSG.KC.OpsF2K

namespace CFSG.KC.OpsF2K
open CFSG.KC.M1F2
open CFSG.SectionRank.Native
open CFSG.KC.Co1F2 (unpackR bind_sound)

public theorem unpackR_idF_eq_one (d : Nat) : unpackR d (idF d) = (ops2 d).one :=
  SurjSeed.unpackR_idF_gen d

end CFSG.KC.OpsF2K
