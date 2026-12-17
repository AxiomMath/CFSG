module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

namespace CFSG

public theorem nonempty_mulEquiv_vec {E : Type*} [CommGroup E] [Finite E]
    (hE : ∀ x : E, x ^ 2 = 1) {n : ℕ} (hcard : Nat.card E = 2 ^ n) :
    Nonempty (E ≃* Multiplicative (Fin n → ZMod 2)) := by
  have hA : ∀ x : Additive E, (2 : ℕ) • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, hE]
    rfl
  let _ : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule hA
  let _ : Fintype (Additive E) := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) (Additive E) = n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive E)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Nat.card_congr Additive.ofMul, hcard] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  exact ⟨AddEquiv.toMultiplicativeRight
    (Module.finBasisOfFinrankEq (ZMod 2) (Additive E) hfin).equivFun.toAddEquiv⟩

end CFSG

namespace CFSG
universe u

public theorem odd_card_units_of_charTwo (L : Type*) [Field L] [Finite L] [CharP L 2] :
    Odd (Nat.card Lˣ) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hu2 : (u : L) * u = 1 := by
    rw [← Units.val_mul, ← pow_two, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : u ≠ 1 := fun h => by
    rw [h, orderOf_one] at hu
    exact absurd hu (by norm_num)
  have hsq : ((u : L) + 1) * ((u : L) + 1) = 0 := by
    have h2' : (2 : L) = 0 := CharTwo.two_eq_zero
    linear_combination hu2 + ((u : L) + 1) * h2'
  have h0 : (u : L) + 1 = 0 := mul_self_eq_zero.1 hsq
  refine hu1 (Units.ext ?_)
  rw [Units.val_one]
  linear_combination h0 - (CharTwo.two_eq_zero : (2 : L) = 0)

end CFSG
