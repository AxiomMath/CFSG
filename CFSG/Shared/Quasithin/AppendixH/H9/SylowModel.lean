module

public import CFSG.Quasithin.AppendixH.H9.AutPair.LeviEmbedding
public import CFSG.Quasithin.AppendixH.H9.SylowModel

namespace CFSG.ASVolI.ChH.AutPair
open scoped Matrix
variable {m : ℕ}

public theorem exists_levi_of_pairActN_fix {A : GL (Fin (m + 1)) (ZMod 2)}
    (h : pairActN (m + 1) A (pairVec (ez m) (ez m)) = pairVec (ez m) (ez m)) :
    ∃ B : GL (Fin m) (ZMod 2), A = levi m B := by
  rw [pairActN_pairVec, pairVec_inj] at h
  exact exists_eq_levi h.1 h.2

end CFSG.ASVolI.ChH.AutPair
