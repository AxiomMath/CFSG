module

public import CFSG.LocalAnalysis.StandardType.GGSporKOrdBMRows
public import CFSG.LocalAnalysis.StandardType.GGSporKOrdersB
public import CFSG.LocalAnalysis.StandardType.GGSporKOrdersM
import CFSG.Shared.Certificates.Kernel.B433Alt.Bound

public section

namespace CFSG.StandardType.SporadicShape

open CFSG CFSG.StandardType CFSG.Assembly CFSG.Blueprint CFSG.Open
  CFSG.EvenSmallLie.CatalogOrders

/-- The carrier `TauCeti.CFSGIndex.sporadic .B` is the presented Baby Monster, which is finite;
recorded as a global instance so that it need not be assumed locally. -/
instance GGSporKOrdBMAsmB_finiteSporadicB : Finite (TauCeti.CFSGIndex.sporadic .B).Group :=
  CFSG.Sporadic.Bridge.B.finite_card_le.1

theorem bmOrd_B_three :
    BMOrd 3 (TauCeti.CFSGIndex.sporadic .B).Group := by
  refine bmOrd_of_rows 3 4154781481226426191177580544000000 ggSporK_card_sporadicB
    (fun lab hlab hd => ?_)
  rw [ordBM_factorization_B_three]
  exact ordBMRow_of_search (by norm_num) (by norm_num) (by norm_num)
    (bmLieSearch_mono (fun t n q o h => by simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢; tauto) ordBM_search_B)
    ordBM_twF4_B (by decide) (by decide) (by decide) lab hlab hd

theorem bmOrd_B_five :
    BMOrd 5 (TauCeti.CFSGIndex.sporadic .B).Group := by
  refine bmOrd_of_rows 5 4154781481226426191177580544000000 ggSporK_card_sporadicB
    (fun lab hlab hd => ?_)
  rw [ordBM_factorization_B_five]
  exact ordBMRow_of_search (by norm_num) (by norm_num) (by norm_num)
    (bmLieSearch_mono (fun t n q o h => by simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢; tauto) ordBM_search_B)
    ordBM_twF4_B (by decide) (by decide) (by decide) lab hlab hd


end CFSG.StandardType.SporadicShape
