module

public meta import Certificates.Kernel.SporSch.HN.GenNTree
public import Certificates.Kernel.SporSch.HN.GenNTree
import Aesop.Frontend
import Aesop.Frontend.Basic
import Mathlib.Init
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

namespace CFSG.KD.YamakiS0.Gen

meta def recM : List Nat :=
  (String.splitOn (include_str "Rec.0.txt") ",").map String.toNat!

end CFSG.KD.YamakiS0.Gen

#kss_ntree CFSG.KD.YamakiS0.REC CFSG.KD.YamakiS0.Gen.recM
