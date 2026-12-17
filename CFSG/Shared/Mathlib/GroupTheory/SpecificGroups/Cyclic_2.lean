module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace CFSG

public theorem eq_of_orderOf_two {G : Type*} [Group G] [IsCyclic G] [Finite G] {a b : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) : a = b := by
  classical
  have := Fintype.ofFinite G
  have hd : 2 ∣ Fintype.card G := by
    rw [← ha, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard a
  have hcard := IsCyclic.card_orderOf_eq_totient hd
  rw [Nat.totient_two] at hcard
  have hmem : ∀ c : G, orderOf c = 2 → c ∈ Finset.univ.filter (fun c : G => orderOf c = 2) :=
    fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
  exact Finset.card_le_one.1 hcard.le a (hmem a ha) b (hmem b hb)

end CFSG

namespace CFSG

public theorem mulAut_comm_of_isCyclic {N : Type*} [Group N] [IsCyclic N] (a b : MulAut N) : a * b = b * a :=
  (IsCyclic.mulAutMulEquiv N).injective (by rw [map_mul, map_mul, mul_comm])

end CFSG
