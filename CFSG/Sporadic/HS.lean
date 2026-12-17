module

public import CFSG.Sporadic.HS.Simple
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.VecCert.HSFinal
public import Certificates.Data.CFSGNative.HS.Data
public meta import Certificates.Data.CFSGNative.HS.Data

public section

namespace CFSG.Sporadic.HS

open CFSG.Blueprint CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem hsFacts :
    Facts Native.hsData 3 := facts_of_vecCert _ CertificateChecks.KernelVec.HS.vecCert_hs

theorem isSimpleGroup_HS : IsSimpleGroup NativeSporadic.HS :=
  isSimpleGroup_seedUnits hsFacts (by decide) (by decide) (k := 4) rfl (by decide)
    (by norm_num [Native.hsData]) (by norm_num [Native.hsData]) (by norm_num [Native.hsData])
    (by decide) (by decide)

theorem card_HS : Nat.card NativeSporadic.HS = 44352000 := by
  have h : Nat.card NativeSporadic.HS = _ := card_seedUnits hsFacts
  rw [h]
  decide

theorem fam_hs_simplicity :
    Finite NativeSporadic.HS ∧ Nontrivial NativeSporadic.HS ∧
    IsSimpleGroup NativeSporadic.HS := by
  have hs := isSimpleGroup_HS
  refine ⟨Nat.finite_of_card_ne_zero (by rw [card_HS]; norm_num), inferInstance, hs⟩

end CFSG.Sporadic.HS

end

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

public theorem card_of_hs {S : Type} [Group S] (h : IsSporadic S .HS) : Nat.card S = 44352000 := by
  obtain ⟨e⟩ := h
  exact (Nat.card_congr e.toEquiv).trans CFSG.Sporadic.HS.card_HS

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

namespace CFSG.QuasithinUnique.Ch1.SporLat.HS
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.HS.Native (hsData)

public theorem hs_card : Nat.card (J hsData) = 2 ^ 9 * 86625 := by
  have hcard0 : Nat.card (J hsData) = 44352000 :=
    (Nat.card_congr (seedEquiv CFSG.Sporadic.HS.hsFacts.toBaseFacts).toEquiv).symm.trans CFSG.Sporadic.HS.card_HS
  rw [hcard0]; norm_num

end CFSG.QuasithinUnique.Ch1.SporLat.HS

namespace CFSG.RankThree.Asc83Table.HS
open CFSG.Blueprint

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.Hering129C.not_twentySeven_dvd_HS : ¬ 27 ∣ Nat.card NativeSporadic.HS := by
  rw [CFSG.Sporadic.HS.card_HS]
  decide

end CFSG.RankThree.Asc83Table.HS

namespace CFSG.Sporadic.Schreier
open CFSG.Sporadic.SmallF2

public theorem hsBase : BaseFacts CFSG.Sporadic.HS.Native.hsData := CFSG.Sporadic.HS.hsFacts.toBaseFacts

end CFSG.Sporadic.Schreier
