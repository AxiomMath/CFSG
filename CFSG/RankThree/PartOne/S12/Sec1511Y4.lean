module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.RankThree.PartOne.CTP.StrongPGlue
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic

public section

namespace CFSG.RankThree.PartOne

open CFSG CFSG.ABGLocalTools StrongP

namespace Sec1511

theorem not_five_dvd_card_of_isPGroup_two {H : Type*} [Group H] [Finite H] (hH : IsPGroup 2 H) :
    ¬ 5 ∣ Nat.card H := by
  obtain ⟨k, hk⟩ := hH.exists_card_eq
  rw [hk]
  intro hdvd
  have h5 : Nat.Prime 5 := by norm_num
  have h2 : 5 ∣ 2 := h5.dvd_of_dvd_pow hdvd
  omega

section GLevel

variable {G : Type} [Group G] [Finite G]

end GLevel

end Sec1511

end CFSG.RankThree.PartOne
