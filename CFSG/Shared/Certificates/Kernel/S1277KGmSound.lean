module

public import Certificates.Data.S1277MLine
public import Mathlib.Data.Finset.Card
import CFSG.Certificates.Kernel.S1277KGmSound

namespace CFSG.KS.S1277Gm
open CFSG.Quasithin.H13.S127.Mod

public theorem orbitSize_eq_card (G : List B6) (c : ℕ) :
    Certificates.Data.S1277MLine.orbitSize G c = (G.map fun B => B.app c).toFinset.card := by
  obtain ⟨nd, hm⟩ := dedupAux_spec (G.map fun B => B.app c) [] List.nodup_nil
  rw [Certificates.Data.S1277MLine.orbitSize, Certificates.Data.S1277MLine.dedupN,
    ← List.toFinset_card_of_nodup nd]
  congr 1
  ext x
  simp [hm]

end CFSG.KS.S1277Gm
