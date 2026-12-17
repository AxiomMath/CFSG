module

public import CFSG.Quasithin.Recognition.GoldschmidtFan86Sec5PCore

public section

namespace CFSG.Quasithin.Fan86

open SimpleGraph CFSG.Quasithin.F6.GoldAmL3T

variable {V G : Type*} [Group G] [MulAction G V] {Γ : SimpleGraph V}

theorem exists_central_involution_of_isPGroup {H : Subgroup G} [Finite H] [Nontrivial H]
    (hH : IsPGroup 2 H) :
    ∃ z ∈ H, z ≠ 1 ∧ z * z = 1 ∧ ∀ g ∈ H, g * z = z * g := by
  have hZ : Nontrivial (Subgroup.center H) := hH.center_nontrivial
  have hZp : IsPGroup 2 (Subgroup.center H) := hH.to_subgroup _
  have hcard : Nat.card (Subgroup.center H) ≠ 1 := by
    have := Finite.one_lt_card (α := Subgroup.center H)
    omega
  have hdvd : 2 ∣ Nat.card (Subgroup.center H) := hZp.card_eq_or_dvd.resolve_left hcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center H) 2 hdvd
  have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  refine ⟨((x : H) : G), (x : H).2, ?_, ?_, fun g hg => ?_⟩
  · intro h1
    have : x = 1 := Subtype.ext (Subtype.ext h1)
    rw [this, orderOf_one] at hx
    omega
  · have := congrArg (fun y : Subgroup.center H => ((y : H) : G)) hx2
    simpa [pow_two] using this
  · have := Subgroup.mem_center_iff.1 x.2 ⟨g, hg⟩
    exact congrArg (fun y : H => (y : G)) this

namespace FanTree

variable (F : FanTree Γ G)
include F

theorem exists_involutive_moving {β α : V} (hβα : Γ.Adj β α) :
    ∃ y ∈ MulAction.stabilizer G β, y • α ≠ α ∧ (y * y) • α = α := by
  obtain ⟨a, haβ, hne⟩ := F.exists_adj_ne β α
  obtain ⟨e, he, heK, he2⟩ := F.exists_local_involution haβ
  refine ⟨e, he.1, fun h => heK ?_, mem_nbrStab.1 he2 α hβα⟩
  intro w hw
  exact F.frobenius_two β a α haβ hβα hne e he.1 (MulAction.mem_stabilizer_iff.1 he.2) h w hw

end FanTree

end CFSG.Quasithin.Fan86
