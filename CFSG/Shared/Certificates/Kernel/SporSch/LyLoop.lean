module

public import Certificates.Data.Kernel.SporSch.LySyl
import CFSG.Certificates.Kernel.SporSch.LyLoop

namespace CFSG.KS.SporSch.LyGLQ
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.SporSch.LySyl

public theorem tpowK_succ (MT : Nat → Nat) (x e : Nat) : tpowK MT x (e + 1) = tmK MT (tpowK MT x e) x := by
  change strictN (tpowK MT x e) (fun a => tmK MT a x) = _
  exact LyLoop.strictN_eqP _ _

end CFSG.KS.SporSch.LyGLQ
