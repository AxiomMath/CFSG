module

public import CFSG.LocalAnalysis.StandardType.GGSporKOrdBMRows
public import CFSG.LocalAnalysis.StandardType.GGSporKOrdersB
public import CFSG.LocalAnalysis.StandardType.GGSporKOrdersM

public section

namespace CFSG.StandardType.SporadicShape

open CFSG CFSG.StandardType CFSG.Assembly CFSG.Blueprint CFSG.Open
  CFSG.EvenSmallLie.CatalogOrders

/-- The presented carrier `TauCeti.CFSGIndex.sporadic .M` is the Monster, hence finite; recorded as
a global instance so it need not be assumed locally. -/
instance GGSporKOrdBMAsmM35_finiteSporadicM : Finite (TauCeti.CFSGIndex.sporadic .M).Group := by
  apply Nat.finite_of_card_ne_zero
  rw [ggSporK_card_sporadicM]
  norm_num

theorem bmOrd_M_three : BMOrd 3 (TauCeti.CFSGIndex.sporadic .M).Group := by
  refine bmOrd_of_rows 3 808017424794512875886459904961710757005754368000000000 ggSporK_card_sporadicM
    (fun lab hlab hd => ?_)
  rw [ordBM_factorization_M_three]
  exact ordBMRow_of_search (by norm_num) (by norm_num) (by norm_num)
    (bmLieSearch_mono (fun t n q o h => by simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢; tauto) ordBM_search_M)
    ordBM_twF4_M (by decide) (by decide) (by decide) lab hlab hd

theorem bmOrd_M_five : BMOrd 5 (TauCeti.CFSGIndex.sporadic .M).Group := by
  refine bmOrd_of_rows 5 808017424794512875886459904961710757005754368000000000 ggSporK_card_sporadicM
    (fun lab hlab hd => ?_)
  rw [ordBM_factorization_M_five]
  exact ordBMRow_of_search (by norm_num) (by norm_num) (by norm_num)
    (bmLieSearch_mono (fun t n q o h => by simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢; tauto) ordBM_search_M)
    ordBM_twF4_M (by decide) (by decide) (by decide) lab hlab hd


end CFSG.StandardType.SporadicShape
