module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Sporadic.Schreier.ONActions
import CFSG.Sporadic.ONOddCore.LocalAutOrders
import CFSG.Sporadic.ONOddCore.OuterEmbeds

namespace CFSG.Sporadic.SteinbergBI
open CFSG.ONSchreier
open CFSG.Sporadic.ONOddCore
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem card_outer_Pv_dvd_four : Nat.card (Outer Pv) ∣ 4 := by
  have h := CFSG.LocalAnalysis.ComponentInitial.card_outer_dvd_card_outer Mv
    Mv_conjugacyInvariant fun φ hφ => MonoidHom.mem_range.1
      (r3e_on_involution_centralizer_pointwise_automorphisms_inner.2.2 φ
        fun m hm => hφ m (mem_Mv.2 hm))
  rwa [Nat.card_congr (equivalence (Subgroup.subgroupOfEquivOfLe onM_le)).toEquiv,
    card_outer_M] at h

end CFSG.Sporadic.SteinbergBI
