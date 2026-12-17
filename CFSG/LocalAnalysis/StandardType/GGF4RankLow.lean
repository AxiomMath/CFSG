module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveRest
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.StandardType

open CFSG.Assembly

theorem ggF4Orig_three_le_card {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Bs : Subgroup G} (hBs : IsElemAbelian p Bs) {x : G} (hx : x ∈ Bs)
    (h4 : p ^ 4 ≤ Nat.card Bs) {ι : Type} [Fintype ι] {M : CoxeterMatrix ι}
    {A : Subgroup (MulAut ↥Bs)} (hW : GGWeylOfType p M A)
    (hfix : ∀ b : ↥Bs, (∀ ψ ∈ A, ψ b = b) → (b : G) ∈ Subgroup.zpowers x) :
    3 ≤ Fintype.card ι := by
  let x' : ↥Bs := ⟨x, hx⟩
  have hx'p : x' ^ p = 1 := by
    refine Subtype.ext ?_
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact hBs.2 x hx
  have hNcard : Nat.card (Subgroup.zpowers x') ≤ p := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hx'p)
  have hfixN : ∀ b : ↥Bs, (∀ ψ ∈ A, ψ b = b) → b ∈ Subgroup.zpowers x' := by
    intro b hb
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hfix b hb)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    simpa [Subgroup.coe_zpow, x'] using hn
  have hmain := card_le_pow_mul_card_of_weylOfType hW (Subgroup.zpowers x') hfixN
  have h5 : p ^ 4 ≤ p ^ (Fintype.card ι + 1) :=
    calc p ^ 4 ≤ Nat.card Bs := h4
      _ ≤ p ^ Fintype.card ι * Nat.card (Subgroup.zpowers x') := hmain
      _ ≤ p ^ Fintype.card ι * p := Nat.mul_le_mul_left _ hNcard
      _ = p ^ (Fintype.card ι + 1) := (pow_succ p _).symm
  have h6 := (Nat.pow_le_pow_iff_right hp.one_lt).mp h5
  omega

end CFSG.StandardType

end
