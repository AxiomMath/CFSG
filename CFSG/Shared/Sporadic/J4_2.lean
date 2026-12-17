module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Sporadic.J4.QTRankProof
import CFSG.LocalAnalysis.QuasithinUnique.K1.EvenClassicalStrong
import CFSG.Sporadic.J4

namespace CFSG.Quasithin.J4Loc
open CFSG.QuasithinUnique
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.QT

public theorem isSylowTwoOf_P0 :
    IsSylowTwoOf P0 ⊤ := by
  have hF : J4Facts := j4Facts
  have hM := hF.mat
  let P0s : Sylow 2 J := Sylow.ofCard P0 (by rw [card_P0 hM hF, card_J_factorization hF])
  have h := K1.isSylowTwoOf_top_iff.2 ⟨P0s.isPGroup, P0s.not_dvd_index⟩
  rwa [Sylow.coe_ofCard] at h

end CFSG.Quasithin.J4Loc
