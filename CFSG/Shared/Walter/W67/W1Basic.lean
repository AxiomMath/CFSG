module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Walter.W67.W1Basic

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem v_cenb_gen {M : Subgroup G} (_hM : IsMulCommutative M) {c : G} (hc : orderOf c = 3)
    (hcN : c ∈ Subgroup.normalizer (M : Set G)) (hcM : c ∉ M)
    (hZ : Nat.card (M ⊓ Cen c : Subgroup G) = 9) :
    ∀ T : Subgroup G, T ≤ (M ⊔ Subgroup.zpowers c) ⊓ Cen c →
      Nat.card T ≤ 27 ∧ (Nat.card T = 27 → c ∈ T) := by
  intro T hT
  set W : Subgroup G := (M ⊓ Cen c) ⊔ Subgroup.zpowers c with hW
  have hcomm : ∀ x ∈ (M ⊓ Cen c : Subgroup G), ∀ y ∈ Subgroup.zpowers c, x * y = y * x := by
    intro x hx y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have : Commute x c := by
      have := (Subgroup.mem_centralizer_iff.mp hx.2) c rfl
      exact this.symm
    exact (this.zpow_right n).eq
  have hinf : (M ⊓ Cen c : Subgroup G) ⊓ Subgroup.zpowers c = ⊥ := by
    have := v_zpowers_inf_eq_bot hc hcM
    refine le_bot_iff.mp (fun x hx => ?_)
    have h1 : x ∈ Subgroup.zpowers c ⊓ M := ⟨hx.2, hx.1.1⟩
    rw [this] at h1
    exact h1
  have hWcard : Nat.card W = 27 := by
    obtain ⟨h, -⟩ := CFSG.Walter.W67.card_sup_mul_card_inf_of_commute _ _ hcomm
    rw [hinf, Subgroup.card_bot, mul_one, hZ, Nat.card_zpowers, hc] at h
    simpa using h
  have hTW : T ≤ W := by
    intro t ht
    have h1 := hT ht
    have hm : (t : G) ∈ (↑(M ⊔ Subgroup.zpowers c) : Set G) := h1.1
    rw [Subgroup.coe_mul_of_right_le_normalizer_left M _ ((Subgroup.zpowers_le).mpr hcN)] at hm
    obtain ⟨m, hm, y, hy, rfl⟩ := hm
    have hy' : y ∈ Cen c := by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ((Commute.refl x).zpow_right n).eq
    have hm' : m ∈ Cen c := by
      have := Subgroup.mul_mem _ h1.2 (Subgroup.inv_mem _ hy')
      simpa using this
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hm, hm'⟩) (Subgroup.mem_sup_right hy)
  refine ⟨hWcard ▸ Subgroup.card_le_of_le hTW, fun h27 => ?_⟩
  have : T = W := Subgroup.eq_of_le_of_card_ge hTW (by rw [h27, hWcard])
  rw [this]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers c)

end CFSG.RankThree.PartTwo.Sec21.FF79.H4
