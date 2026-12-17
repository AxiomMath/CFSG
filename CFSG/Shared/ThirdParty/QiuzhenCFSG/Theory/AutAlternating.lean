module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating

namespace CFSG.OddStandard.AltStdSec.SwapPartner

public theorem card_mulAut_alternatingGroup (n : ℕ) (hn : 5 ≤ n) (hn6 : n ≠ 6) :
    Nat.card (MulAut (alternatingGroup (Fin n))) = n.factorial := by
  have hbij := CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj n hn hn6
  have hcard : Nat.card (MulAut (alternatingGroup (Fin n))) = Nat.card (Equiv.Perm (Fin n)) :=
    Nat.card_congr
      (Equiv.ofBijective (MulAut.conjNormal (H := alternatingGroup (Fin n))) hbij).symm
  rw [hcard, Nat.card_perm, Nat.card_fin]

end CFSG.OddStandard.AltStdSec.SwapPartner
