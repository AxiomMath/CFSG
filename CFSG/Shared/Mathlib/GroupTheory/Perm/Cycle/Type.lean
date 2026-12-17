module

public import Mathlib.GroupTheory.Perm.Cycle.Type

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Group X] in
public theorem exists_fixed_of_involutive {f : X → X} (hf : Function.Involutive f)
    (hX : Odd (Nat.card X)) : ∃ x, f x = x := by
  classical
  have := Fintype.ofFinite X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hσ : hf.toPerm f ^ 2 ^ 1 = 1 := by
    ext x
    simp [sq, hf x]
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2)
    (by rw [← Nat.card_eq_fintype_card]; exact hX.not_two_dvd_nat) hσ
  exact ⟨x, hx⟩

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps86
open Equiv
open Equiv.Perm

public theorem cycleType_two :
    (swap (0 : Fin 7) 1 * swap 2 3).cycleType = Multiset.replicate 2 2 := by
  have h := cycleType_swap_mul_swap_of_nodup (α := Fin 7) (x := 0) (y := 1) (z := 2) (t := 3)
    (by decide)
  simpa using h

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps86

namespace CFSG

open Equiv in
open Equiv.Perm in
public theorem ct_swap {i j : Fin 7} (h : i ≠ j) : (swap i j).cycleType = {2} := by
  rw [(isCycle_swap h).cycleType, card_supportFinset_swap h]

end CFSG

namespace CFSG.GH74.Generic.S45

public theorem odd_card_of_forall_odd_orderOf {U : Type} [Group U] [Finite U] {Q : Subgroup U}
    (h : ∀ q ∈ Q, Odd (orderOf q)) : Odd (Nat.card Q) := by
  by_contra hcon
  have h2 : 2 ∣ Nat.card Q := by
    rcases Nat.even_or_odd (Nat.card Q) with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hcon
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 h2
  have hq' : orderOf (q : U) = 2 := by rw [Subgroup.orderOf_coe]; exact hq
  have := h q q.2
  rw [hq'] at this
  exact absurd this (by decide)

end CFSG.GH74.Generic.S45

namespace CFSG.GF2Type.Smith1979.Case2
variable {α : Type*}

public theorem card_fixed_modEq [Finite α] (f : α → α) {p : ℕ} [hp : Fact p.Prime]
    (hf : f^[p] = id) :
    Nat.card α ≡ (Function.fixedPoints f).ncard [MOD p] := by
  classical
  have := Fintype.ofFinite α
  have hE : (show Function.End α from f) ^ (p ^ 1) = 1 := by
    rw [pow_one]
    exact hf
  have h := Equiv.Perm.card_fixedPoints_modEq hE
  rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  convert h using 2

end CFSG.GF2Type.Smith1979.Case2

namespace CFSG

public theorem odd_natCard_of_forall_odd_orderOf {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ x ∈ H, Odd (orderOf x)) : Odd (Nat.card H) := by
  by_contra hne
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne))
  have h1 := h x x.2
  rw [Subgroup.orderOf_coe, hx] at h1
  exact absurd h1 (by decide)

end CFSG
