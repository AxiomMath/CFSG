module

public import CFSG.Quasithin.Background.F6GoldschmidtList
public import CFSG.Quasithin.Background.F6Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin.F6.GoldAmL4

open CFSG.Quasithin.F6

theorem IsCentralProduct₂.pow_four {R : Type*} [Group R]
    (h : IsCentralProduct₂ R (Multiplicative (ZMod 4)) (QuaternionGroup 2)) (r : R) :
    r ^ 4 = 1 := by
  obtain ⟨A', B', hsup, hcomm, ⟨eA⟩, ⟨eB⟩, -⟩ := h
  have hr : r ∈ A' ⊔ B' := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := sup_eq_mul_of_comm hcomm r hr
  have hab : Commute a b := hcomm a ha b hb
  have hA4 : ∀ z : Multiplicative (ZMod 4), z ^ 4 = 1 := by decide
  have hB4 : ∀ z : QuaternionGroup 2, z ^ 4 = 1 := by decide
  have ha4 : a ^ 4 = 1 := by
    have : (⟨a, ha⟩ : ↥A') ^ 4 = 1 := eA.injective (by rw [map_pow, hA4, map_one])
    simpa using congrArg Subtype.val this
  have hb4 : b ^ 4 = 1 := by
    have : (⟨b, hb⟩ : ↥B') ^ 4 = 1 := eB.injective (by rw [map_pow, hB4, map_one])
    simpa using congrArg Subtype.val this
  rw [hab.mul_pow, ha4, hb4, one_mul]

theorem IsCentralProduct₂.not_comm {R : Type*} [Group R]
    (h : IsCentralProduct₂ R (Multiplicative (ZMod 4)) (QuaternionGroup 2)) :
    ∃ x y : R, x * y ≠ y * x := by
  obtain ⟨A', B', -, -, ⟨eA⟩, ⟨eB⟩, -⟩ := h
  obtain ⟨u, v, huv⟩ : ∃ u v : QuaternionGroup 2, u * v ≠ v * u := by decide
  refine ⟨(eB.symm u : R), (eB.symm v : R), fun hc => huv ?_⟩
  have : eB.symm u * eB.symm v = eB.symm v * eB.symm u := Subtype.ext hc
  have := congrArg eB this
  simpa using this

end CFSG.Quasithin.F6.GoldAmL4
