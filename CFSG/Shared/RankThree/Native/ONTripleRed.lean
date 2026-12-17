module

public import CFSG.Sporadic.Schreier.ONActions
import CFSG.RankThree.Native.ONTripleRed
import CFSG.Sporadic.ONOddCore.PointwiseInner

namespace CFSG.ComponentClassification.RankTwoSporadic.ONan
open Subgroup
open CFSG.ONSchreier
open CFSG.Sporadic.ONOddCore

public theorem center_Pv :
    center ↥Pv = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥Pv) with h | h
  · exact h
  · exfalso
    apply r3e_on_involution_centralizer_pointwise_automorphisms_inner.2.1
    ext x
    have hx := mem_center_iff.mp (h ▸ mem_top zP) x
    simp [MulAut.conj_apply, ← hx]

end CFSG.ComponentClassification.RankTwoSporadic.ONan
