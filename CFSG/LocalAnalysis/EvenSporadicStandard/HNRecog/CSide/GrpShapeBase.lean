module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Shapes
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.GzClass.A5CentBase
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Aschbacher.BaseEmb
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_2

@[expose] public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.HNRecog.CSide

open CFSG.EvenSporadicStandard.HNRecog CFSG.EvenSporadicStandard.HNRecog.Section3

open scoped Classical

def cSideShape_a5CentCard (x : alternatingGroup (Fin 5)) : ℕ :=
  ((Finset.univ : Finset (alternatingGroup (Fin 5))).filter fun y => y * x = x * y).card

theorem cSideShape_a5CentCard_three :
    ∀ x : alternatingGroup (Fin 5), x ^ 3 = 1 → x ≠ 1 → cSideShape_a5CentCard x = 3 := by
  decide +kernel

theorem cSideShape_a5CentCard_five :
    ∀ x : alternatingGroup (Fin 5), x ^ 5 = 1 → x ≠ 1 → cSideShape_a5CentCard x = 5 := by
  decide +kernel

theorem cSideShape_card_centralizer_a5 {p : ℕ} (hp : p = 3 ∨ p = 5)
    {x : alternatingGroup (Fin 5)} (hx : orderOf x = p) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) = p := by
  have hxpow : x ^ p = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    rcases hp with h3 | h5 <;> omega
  have hcard : cSideShape_a5CentCard x = p := by
    rcases hp with h3 | h5
    · rw [h3] at hxpow ⊢
      exact cSideShape_a5CentCard_three x hxpow hx1
    · rw [h5] at hxpow ⊢
      exact cSideShape_a5CentCard_five x hxpow hx1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun y : alternatingGroup (Fin 5) =>
      y ∈ Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) =
      (Finset.univ.filter fun y : alternatingGroup (Fin 5) => y * x = x * y) := by
    apply Finset.filter_congr
    intro y _
    simp [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  rw [hfilter]
  simpa [cSideShape_a5CentCard] using hcard

noncomputable def cSideShape_centralizerMulEquiv {p : ℕ} (hp : p = 3 ∨ p = 5)
    {x : alternatingGroup (Fin 5)}
    (hx : Nat.card ↥(Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) = p) :
    ↥(Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) ≃* Z p := by
  haveI : Fact p.Prime := ⟨hp.elim (fun h => h ▸ Nat.prime_three) (fun h => h ▸ Nat.prime_five)⟩
  have hZp : Nat.card (Z p) = p := by
    show Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact mulEquivOfPrimeCardEq hx hZp

noncomputable def cSideShape_conjCentralizerMulEquiv (b u : A5WrTwo) :
    ↥(Subgroup.centralizer ({u} : Set A5WrTwo)) ≃*
      ↥(Subgroup.centralizer ({b * u * b⁻¹} : Set A5WrTwo)) where
  toFun k := ⟨b * k * b⁻¹, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hk : (k : A5WrTwo) * u = u * k := Subgroup.mem_centralizer_singleton_iff.mp k.2
    calc (b * k * b⁻¹) * (b * u * b⁻¹) = b * (k * u) * b⁻¹ := by group
      _ = b * (u * k) * b⁻¹ := by rw [hk]
      _ = (b * u * b⁻¹) * (b * k * b⁻¹) := by group⟩
  invFun k := ⟨b⁻¹ * k * b, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hk : (k : A5WrTwo) * (b * u * b⁻¹) = (b * u * b⁻¹) * k :=
      Subgroup.mem_centralizer_singleton_iff.mp k.2
    calc (b⁻¹ * k * b) * u = b⁻¹ * (k * (b * u * b⁻¹)) * b := by group
      _ = b⁻¹ * ((b * u * b⁻¹) * k) * b := by rw [hk]
      _ = u * (b⁻¹ * k * b) := by group⟩
  left_inv k := Subtype.ext (by group)
  right_inv k := Subtype.ext (by group)
  map_mul' k l := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

abbrev cSideShape_swap : A5WrTwo := ⟨1, Multiplicative.ofAdd 1⟩

theorem cSideShape_swap_mul_self : cSideShape_swap * cSideShape_swap = 1 := by
  apply RegularWreathProduct.ext
  · funext q
    simp [cSideShape_swap, RegularWreathProduct.mul_def, ofAdd_one_mul_self]
  · simp [cSideShape_swap, RegularWreathProduct.mul_def, ofAdd_one_mul_self]

noncomputable def cSideShape_t (r : Z 2) : A5WrTwo :=
  if r = 1 then 1 else cSideShape_swap

theorem cSideShape_t_mul (r r' : Z 2) :
    cSideShape_t (r * r') = cSideShape_t r * cSideShape_t r' := by
  rcases zmodTwo_cases r with rfl | rfl <;>
    rcases zmodTwo_cases r' with rfl | rfl <;>
    simp [cSideShape_t, cSideShape_swap, ofAdd_one_mul_self, cSideShape_swap_mul_self]

theorem cSideShape_t_right (r : Z 2) : (cSideShape_t r).right = r := by
  rcases zmodTwo_cases r with rfl | rfl
  · simp [cSideShape_t]
  · rw [cSideShape_t, ite_eq_right CFSG.ofAdd_one_ne_one]

theorem cSideShape_t_mul_baseEmb (r : Z 2) (a b : alternatingGroup (Fin 5)) :
    cSideShape_t r * A5WrTwo.baseEmb (a, b) =
      A5WrTwo.baseEmb (if r = 1 then (a, b) else (b, a)) * cSideShape_t r := by
  rcases zmodTwo_cases r with rfl | rfl
  · simp [cSideShape_t]
  · rw [cSideShape_t, ite_eq_right CFSG.ofAdd_one_ne_one, ite_eq_right CFSG.ofAdd_one_ne_one]
    calc cSideShape_swap * A5WrTwo.baseEmb (a, b)
        = (cSideShape_swap * A5WrTwo.baseEmb (a, b) * cSideShape_swap⁻¹) * cSideShape_swap := by
          group
      _ = A5WrTwo.baseEmb (b, a) * cSideShape_swap := by
          rw [A5WrTwo.swap_mul_baseEmb_mul_inv]

theorem cSideShape_t_baseEmb_diag (x : alternatingGroup (Fin 5)) (r : Z 2) :
    cSideShape_t r * A5WrTwo.baseEmb (x, x) =
      A5WrTwo.baseEmb (x, x) * cSideShape_t r := by
  rw [cSideShape_t_mul_baseEmb]
  simp

theorem cSideShape_baseEmb_diag_comm (x c d : alternatingGroup (Fin 5))
    (hc : c ∈ Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5))))
    (hd : d ∈ Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 5)))) :
    A5WrTwo.baseEmb (c, d) * A5WrTwo.baseEmb (x, x) =
      A5WrTwo.baseEmb (x, x) * A5WrTwo.baseEmb (c, d) := by
  rw [← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (Subgroup.mem_centralizer_singleton_iff.mp hc)
    (Subgroup.mem_centralizer_singleton_iff.mp hd)

end CFSG.EvenSporadicStandard.HNRecog.CSide
