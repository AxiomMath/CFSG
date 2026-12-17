module

public import CFSG.Foundations.Basic
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Lemma27ComponentLayer

namespace CFSG.EvenSporadicStandard.Induction.Balance

public theorem four_dvd_card_of_isQuasisimple {Q : Type} [Group Q] [Finite Q]
    (h : CFSG.IsQuasisimple Q) : 4 ∣ Nat.card Q := by
  obtain ⟨hperf, hsimple, a, b, hab⟩ := h
  refine CFSG.GorensteinWalter.isQuasisimple_four_dvd_card
    ⟨?_, Group.isPerfect_def.1 hperf, hsimple⟩
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hsub : Subsingleton (Q ⧸ Subgroup.center Q) :=
    Quotient.instSubsingletonQuotient (QuotientGroup.leftRel (Subgroup.center Q))
  exact hab (hsub.elim (a * b) (b * a))

end CFSG.EvenSporadicStandard.Induction.Balance
