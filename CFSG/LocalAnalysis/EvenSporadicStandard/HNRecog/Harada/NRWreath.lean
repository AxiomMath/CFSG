module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Defs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_2

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Harada

open Subgroup

@[expose] def wrBase : alternatingGroup (Fin 5) × alternatingGroup (Fin 5) →* A5WrTwo where
  toFun p := ⟨fun x => if x = 1 then p.1 else p.2, 1⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext x
      by_cases h : x = 1 <;> simp [h]
    · rfl
  map_mul' p q := by
    apply RegularWreathProduct.ext
    · funext x
      change (if x = 1 then (p * q).1 else (p * q).2) =
        (if x = 1 then p.1 else p.2) *
          (if (1 : Multiplicative (ZMod 2))⁻¹ * x = 1 then q.1 else q.2)
      rcases zmodTwo_cases x with rfl | rfl <;>
        simp
    · simp [RegularWreathProduct.mul_def]

@[expose] def wrSwap : A5WrTwo := ⟨1, Multiplicative.ofAdd 1⟩

theorem wrBase_injective : Function.Injective wrBase := by
  intro p q h
  have h1 : p.1 = q.1 := by
    simpa [wrBase] using congrArg (fun g : A5WrTwo => g.left 1) h
  have h2 : p.2 = q.2 := by
    simpa [wrBase, ofAdd_one_ne_one] using
      congrArg (fun g : A5WrTwo => g.left (Multiplicative.ofAdd 1)) h
  exact Prod.ext h1 h2

theorem wrSwap_notMem_range_wrBase : wrSwap ∉ wrBase.range := by
  intro h
  obtain ⟨p, hp⟩ := MonoidHom.mem_range.mp h
  have hright : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
    simpa [wrBase, wrSwap] using congrArg (fun g : A5WrTwo => g.right) hp.symm
  exact ofAdd_one_ne_one hright

theorem index_range_wrBase : wrBase.range.index = 2 := by
  have hcard : Nat.card wrBase.range * wrBase.range.index = Nat.card A5WrTwo :=
    Subgroup.card_mul_index wrBase.range
  have hrange : Nat.card wrBase.range =
      Nat.card (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
    (Nat.card_congr (MonoidHom.ofInjective wrBase_injective).toEquiv).symm
  have hprod : Nat.card (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) = 3600 := by
    rw [Nat.card_prod, card_alternatingGroup_fin_five]
  rw [Section3.card_A5WrTwo_eq, hrange, hprod] at hcard
  omega

theorem wrSwap_mul_wrBase_mul_inv (p : alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :
    wrSwap * wrBase p * wrSwap⁻¹ = wrBase p.swap := by
  have hσ2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) *
      (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by decide
  have hσinv : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))⁻¹ =
      Multiplicative.ofAdd 1 := inv_eq_of_mul_eq_one_right hσ2
  apply RegularWreathProduct.ext
  · funext x
    rcases zmodTwo_cases x with rfl | rfl <;>
      simp [wrSwap, wrBase, Prod.swap, RegularWreathProduct.mul_def]
  · simp [wrSwap, wrBase, RegularWreathProduct.mul_def]

theorem wrSwap_mul_self : wrSwap * wrSwap = wrBase 1 := by
  have hσ2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) *
      (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by decide
  have hσinv : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))⁻¹ =
      Multiplicative.ofAdd 1 := inv_eq_of_mul_eq_one_right hσ2
  apply RegularWreathProduct.ext
  · funext x
    rcases zmodTwo_cases x with rfl | rfl <;>
      simp [wrSwap, wrBase, RegularWreathProduct.mul_def, hσ2]
  · simp [wrSwap, wrBase, RegularWreathProduct.mul_def, hσ2]

end CFSG.EvenSporadicStandard.HNRecog.Harada
