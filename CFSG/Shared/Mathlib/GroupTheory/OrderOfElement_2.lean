module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases

namespace CFSG.Quasithin.H13.F431.SpOut2
universe u
variable {F : Type} [Field F] [Finite F] [CharP F 2] {H : Type u} [Group H] {ψ : H}

omit [Finite F] [CharP F 2] in
public theorem OutProps.mem_zpowers_iff [Finite H] (ψ : H) (x : H) :
    x ∈ Subgroup.zpowers ψ ↔ ∃ s : ℕ, ψ ^ s = x := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf]
  simp [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨s, -, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s % orderOf ψ, Nat.mod_lt _ (orderOf_pos ψ), by rw [pow_mod_orderOf, hs]⟩

end CFSG.Quasithin.H13.F431.SpOut2

namespace CFSG.Walter
variable {M : Type*} [Group M] [Finite M]

omit [Finite M] in
public theorem eq_one_of_mem_center_of_pow (hZ : Odd (Nat.card (Subgroup.center M))) {x : M}
    (hx : x ∈ Subgroup.center M) {m : ℕ} (hxm : x ^ 2 ^ m = 1) : x = 1 := by
  have h1 : orderOf (⟨x, hx⟩ : Subgroup.center M) ∣ 2 ^ m := by
    apply orderOf_dvd_of_pow_eq_one
    exact Subtype.ext (by simpa using hxm)
  have h2 : orderOf (⟨x, hx⟩ : Subgroup.center M) ∣ Nat.card (Subgroup.center M) :=
    orderOf_dvd_natCard _
  have h3 : Nat.Coprime (2 ^ m) (Nat.card (Subgroup.center M)) :=
    Nat.Coprime.pow_left m (Nat.coprime_two_left.mpr hZ)
  have h4 := Nat.eq_one_of_dvd_coprimes h3 h1 h2
  have h5 : (⟨x, hx⟩ : Subgroup.center M) = 1 := orderOf_eq_one_iff.mp h4
  exact congrArg Subtype.val h5

end CFSG.Walter

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem eq_of_mem_zpowers_of_orderOf_eq_two {G : Type} [Group G] [DecidableEq G] {x y : G}
    (hx : orderOf x = 2) (hy : y ∈ Subgroup.zpowers x) (hy1 : y ≠ 1) : y = x := by
  have hxfin : IsOfFinOrder x := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by rw [← hx]; exact pow_orderOf_eq_one x⟩
  rw [hxfin.mem_zpowers_iff_mem_range_orderOf, hx, Finset.mem_image] at hy
  obtain ⟨n, hn, hny⟩ := hy
  rw [Finset.mem_range] at hn
  interval_cases n
  · simp at hny
    exact absurd hny.symm hy1
  · simp at hny
    exact hny.symm

end CFSG.EvenSporadicStandard.HNRecog.Section3
