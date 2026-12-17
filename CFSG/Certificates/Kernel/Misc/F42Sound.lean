module

public import Certificates.Data.Kernel.Misc.F42
public import CFSG.Certificates.Kernel.Misc.F42Defs
public import CFSG.Certificates.Kernel.Spor.PK.F42

public section

namespace CFSG.KC.Misc.F42

open CFSG.LieType.Multipliers.F42 CFSG.F3.Native CFSG.Blueprint.Chevalley

theorem lifts_eq : lifts = liftsOf payloadA payloadB slpText liftRefs := rfl

theorem pairsOK_eq (L : Array Pair) : pairsOK L = pairsOKG f4ArtifactRoots L := rfl

theorem wordOK_eq (L : Array Pair) (k : ℕ) : wordOK L k = wordOKG f4ArtifactRoots commPairs L k :=
  rfl

theorem negOK_eq (L : Array Pair) (i j : ℕ) : negOK L i j = negOKG f4ArtifactRoots L i j := rfl

end CFSG.KC.Misc.F42

end
