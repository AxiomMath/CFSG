module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentySpCoord
public import CFSG.LocalAnalysis.StandardType.GGSpJoinSignedPermBase

namespace CFSG.StandardType.TypeBDatum
open CFSG
open SpCoord
open CFSG.StandardType.SpJoin
open Multiplicative

public lemma tbB_toPerm_permAut {p k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MulAut.toPerm (Fin k → Multiplicative (ZMod p)) (permAut σ) = coordPerm k p σ := by
  ext v; rfl

end CFSG.StandardType.TypeBDatum

namespace CFSG.StandardType.TypeBDatum
open CFSG
open SpCoord
open CFSG.StandardType.SpJoin
open Multiplicative

public lemma tbB_toPerm_sgnAut {p k : ℕ} (i : Fin k) :
    MulAut.toPerm (Fin k → Multiplicative (ZMod p)) (sgnAut i) = coordInv k p i := by
  ext v; rfl

end CFSG.StandardType.TypeBDatum
