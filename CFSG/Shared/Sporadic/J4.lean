module

public import CFSG.LocalAnalysis.SectionRank.SporadicCatalogBase
import CFSG.Sporadic.J1
import CFSG.Sporadic.J4
import CFSG.Sporadic.Mathieu.M11
import CFSG.Sporadic.Mathieu.M12
import CFSG.Sporadic.Mathieu.M22
import CFSG.Sporadic.Mathieu.M23
import CFSG.Sporadic.Mathieu.M24

namespace CFSG.RankThree.OddKernel
open CFSG.SectionRank
open CFSG.Blueprint

public theorem j4OrderHyp : J4OrderHyp := by
  show Nat.card NativeSporadic.J4 ∣ 86775571046077562880
  rw [CFSG.Sporadic.J4.card_J4]

end CFSG.RankThree.OddKernel

namespace CFSG.Quasithin.H13
open CFSG.Blueprint

public theorem three_dvd_card_carrier
    {s : TauCeti.SporadicName}
    (hs : s = .M11 ∨ s = .M12 ∨ s = .M22 ∨ s = .M23 ∨ s = .M24 ∨
      s = .J1 ∨ s = .J2 ∨ s = .J4 ∨ s = .HS ∨ s = .He ∨ s = .Ru) :
    3 ∣ Nat.card (NativeSporadic.Carrier s) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show 3 ∣ Nat.card NativeSporadic.M11
    rw [CFSG.Sporadic.Mathieu.card_M11]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.M12
    rw [CFSG.Sporadic.Mathieu.card_M12]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.M22
    rw [CFSG.Sporadic.Mathieu.card_M22]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.M23
    rw [CFSG.Sporadic.Schreier.m23_card]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.M24
    rw [CFSG.Sporadic.Mathieu.card_M24]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.J1
    rw [CFSG.Sporadic.J1.card_J1]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.J2
    rw [CFSG.Sporadic.J2.card_J2]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.J4
    rw [CFSG.Sporadic.J4.card_J4]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.HS
    rw [CFSG.Sporadic.HS.card_HS]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.He
    rw [CFSG.Sporadic.He.card_He]; norm_num
  · show 3 ∣ Nat.card NativeSporadic.Ru
    rw [CFSG.Sporadic.Ru.card_Ru]; norm_num

end CFSG.Quasithin.H13
