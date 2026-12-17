module

public import CFSG.RankThree.PartOne.S11c.Sec66TFamily

public section

namespace CFSG.RankThree.PartOne.Sec66T

open Subgroup

theorem card_fixSub_eq_of_conj {T C : Type} [Group T] [Group C] (e : T ≃* C) (α : MulAut T)
    (β ψ : MulAut C) (hψ : fixSub (ψ * MulAut.congr e α * ψ⁻¹) = fixSub β) :
    Nat.card (fixSub α) = Nat.card (fixSub β) := by
  have e12 : ↥(fixSub α) ≃* ↥(fixSub β) :=
    ((fixSubEquiv e α).trans (fixSubEquiv ψ (MulAut.congr e α))).trans
      (MulEquiv.subgroupCongr hψ)
  exact Nat.card_congr e12.toEquiv

theorem false_of_two_group_in_card_twenty {G : Type*} [Group G] [Finite G] {R C : Subgroup G}
    (hR : IsPGroup 2 ↥R) (hle : R ≤ C) (hC : Nat.card C = 20) (h16 : 16 ≤ Nat.card R) :
    False := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hR
  have hdvd : Nat.card R ∣ Nat.card C := Subgroup.card_dvd_of_le hle
  rw [hk, hC] at hdvd
  rw [hk] at h16
  have hk4 : 4 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 hk4
  have : 2 ^ 4 ∣ 20 := h4.trans hdvd
  omega

end CFSG.RankThree.PartOne.Sec66T
