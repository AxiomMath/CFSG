module

public import CFSG.Sporadic.HS.Simple
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.VecCert.Co2Final
public import Certificates.Data.CFSGNative.Co2.Data
public meta import Certificates.Data.CFSGNative.Co2.Data

public section

namespace CFSG.Sporadic.Co2

open CFSG.Blueprint CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem co2Facts :
    Facts Native.co2Data 3 := facts_of_vecCert _ CertificateChecks.KernelVec.Co2.vecCert_co2

theorem isSimpleGroup_Co2 : IsSimpleGroup NativeSporadic.Co2 :=
  isSimpleGroup_seedUnits co2Facts (by decide) (by decide) (k := 2) rfl (by decide)
    (by norm_num [Native.co2Data]) (by norm_num [Native.co2Data]) (by norm_num [Native.co2Data])
    (by decide) (by decide)

theorem card_Co2 : Nat.card NativeSporadic.Co2 = 42305421312000 := by
  have h : Nat.card NativeSporadic.Co2 = _ := card_seedUnits co2Facts
  rw [h]
  decide

theorem fam_co2_simplicity :
    Finite NativeSporadic.Co2 ∧ Nontrivial NativeSporadic.Co2 ∧
    IsSimpleGroup NativeSporadic.Co2 := by
  have hs := isSimpleGroup_Co2
  refine ⟨Nat.finite_of_card_ne_zero (by rw [card_Co2]; norm_num), inferInstance, hs⟩

end CFSG.Sporadic.Co2

end

namespace CFSG.Sporadic.Bridge.Co2
open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Co2.Native (co2Data)

public theorem baseFacts : BaseFacts co2Data :=
  CFSG.Sporadic.Co2.co2Facts.toBaseFacts

end CFSG.Sporadic.Bridge.Co2

namespace CFSG.LargeExtraspecial.S14

public theorem factorization_card_Co2 :
    (Nat.card CFSG.Blueprint.NativeSporadic.Co2).factorization 2 = 18 := by
  rw [CFSG.Sporadic.Co2.card_Co2, show (42305421312000 : ℕ) = 2 ^ 18 * 161382375 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

end CFSG.LargeExtraspecial.S14
