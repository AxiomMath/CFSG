module

public import CFSG.Sporadic.HNOddCore.SixD
public import CFSG.Sporadic.SuzOddCore.CompQuot
public import Certificates.Certificate2096
public import Certificates.Certificate2100
public import Certificates.Certificate2104
public import Certificates.Certificate2107
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

public noncomputable section

namespace CFSG.Sporadic.HNOddCore

open CFSG.Sporadic.HNSchreier

theorem cti_hn_six_pair_centralizer_component_simple_quotient_order
    (B : Subgroup (Subgroup.centralizer {t6J} : Subgroup JH)) (hB : CFSG.IsComponent B) :
    Nat.card (B ⧸ Subgroup.center B) = 44352000 := by
  rw [← card_Dr]
  have hker : Group.IsSolvable phi6.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isSolvable_of_card_two card_ker_phi6
  exact CFSG.Sporadic.SuzOddCore.card_quotient_center_of_component phi6.rangeRestrict
    phi6.rangeRestrict_surjective hker Dr index_Dr Dr_simple Dr_noncomm hB

end CFSG.Sporadic.HNOddCore
