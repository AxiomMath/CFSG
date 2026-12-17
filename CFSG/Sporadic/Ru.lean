module

public import CFSG.Sporadic.HS.Simple
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.VecCert.RuFinal
public import Certificates.Data.CFSGNative.Ru.Data
public meta import Certificates.Data.CFSGNative.Ru.Data

public section

namespace CFSG.Sporadic.Ru

open CFSG.Blueprint CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem ruFacts :
    Facts Native.ruData 3 := facts_of_vecCert _ CertificateChecks.KernelVec.Ru.vecCert_ru

theorem isSimpleGroup_Ru : IsSimpleGroup NativeSporadic.Ru :=
  isSimpleGroup_seedUnits ruFacts (by decide) (by decide) (k := 2) rfl (by decide)
    (by norm_num [Native.ruData]) (by norm_num [Native.ruData]) (by norm_num [Native.ruData])
    (by decide) (by decide)

theorem card_Ru : Nat.card NativeSporadic.Ru = 145926144000 := by
  have h : Nat.card NativeSporadic.Ru = _ := card_seedUnits ruFacts
  rw [h]
  decide

theorem fam_ru_simplicity :
    Finite NativeSporadic.Ru ∧ Nontrivial NativeSporadic.Ru ∧
    IsSimpleGroup NativeSporadic.Ru := by
  have hs := isSimpleGroup_Ru
  refine ⟨Nat.finite_of_card_ne_zero (by rw [card_Ru]; norm_num), inferInstance, hs⟩

end CFSG.Sporadic.Ru

end

namespace CFSG.QuasithinUnique.A5.Kc3SporRu
open CFSG.Sporadic.SmallF2
open CFSG.Blueprint.NativeSporadic
open CFSG.Sporadic.Ru.Native (ruData)

public theorem _root_.CFSG.QuasithinUnique.Ch1.SporLat.RuK.ru_card : Nat.card (J ruData) = 2 ^ 14 * 8906625 := by
  have hcard0 : Nat.card (J ruData) = 145926144000 :=
    (Nat.card_congr (seedEquiv CFSG.Sporadic.Ru.ruFacts.toBaseFacts).toEquiv).symm.trans
      CFSG.Sporadic.Ru.card_Ru
  rw [hcard0]
  norm_num

end CFSG.QuasithinUnique.A5.Kc3SporRu

namespace CFSG.Quasithin.H13.LocDbl.RuCert
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Ru.Native (ruData)
set_option maxRecDepth 100000

public theorem ru_card : Nat.card (J ruData) = 145926144000 :=
  (Nat.card_congr (seedEquiv CFSG.Sporadic.Ru.ruFacts.toBaseFacts).toEquiv).symm.trans
    CFSG.Sporadic.Ru.card_Ru

end CFSG.Quasithin.H13.LocDbl.RuCert
