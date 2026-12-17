module

public import CFSG.RankThree.PartTwo.Census.Sporadic.NotCharTwoFacts
public import CFSG.RankThree.PartTwo.Census.Sporadic.Centralizer
public import CFSG.Sporadic.HN.Local.Main
public import CFSG.Sporadic.Bridge.HNSurj
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import Certificates.Kernel.Census.NC2.HNFacts
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

open CFSG.Sporadic.HN.Local in
theorem card_centralizer_HN_of_eleven_dvd
    {u : NativeSporadic.HN} (hu : orderOf u = 2)
    (h11 : 11 ∣ Nat.card (Subgroup.centralizer ({u} : Set NativeSporadic.HN))) :
    Nat.card (Subgroup.centralizer ({u} : Set NativeSporadic.HN)) = 177408000 := by
  have hu2 : u ^ 2 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hu
    omega
  rcases hn_involution_cover u hu2 hu1 with h | h
  · rw [← natCard_centralizer_eq_of_isConj h, hn_card_centralizer_t2]
  · rw [← natCard_centralizer_eq_of_isConj h, hn_card_centralizer_t4] at h11
    exact absurd h11 (by decide)

theorem not_isCharTwoType_HN :
    ¬ CFSG.Assembly.IsCharTwoType NativeSporadic.HN :=
  not_isCharTwoType_of_nc2Facts' CertificateChecks.KernelNC2.HN.facts fun u hu hq => by
    rw [card_centralizer_HN_of_eleven_dvd hu hq,
      k32_factorization_two (show 177408000 = 2 ^ 11 * 86625 by norm_num) (by norm_num)]

theorem excluded433_HN :
    Excluded433 (.sporadic .HN) :=
  @excluded433_sporadic_of_not_isCharTwoType .HN NativeSporadic.HN Units.instGroup
    (fun _ => CFSG.Sporadic.Bridge.HN.nonempty_mulEquiv.map MulEquiv.symm) not_isCharTwoType_HN

end CFSG.RankThree.PartTwo.Census
