module

public import CFSG.Sporadic.J4.QT2LocCntProofBase
import CFSG.Sporadic.Schreier.J4SNoCompCoverBase

namespace CFSG.Sporadic.J4.QT2

public theorem rep_zero : rep 0 = w₀ := by
  simp [rep, uElt, repPaths, pathElt]

end CFSG.Sporadic.J4.QT2
