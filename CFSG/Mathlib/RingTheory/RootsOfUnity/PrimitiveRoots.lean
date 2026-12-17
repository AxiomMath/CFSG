module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Supplementary lemmas for `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`

Lemmas about notions from `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_isPrimitiveRoot_three_of_dvd (K : Type) [Field K] [Finite K]
    (h : 3 ∣ Nat.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype Kˣ := Fintype.ofFinite _
  have hdvd : 3 ∣ Nat.card Kˣ := by
    rw [Nat.card_units]
    exact h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 (by rwa [Nat.card_eq_fintype_card] at hdvd)
  exact ⟨(x : K), IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hx)⟩

theorem exists_primitiveRoot_of_dvd {K : Type} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ∣ Nat.card Kˣ := by rw [Nat.card_units]; exact hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h1
  refine ⟨(x : K), IsPrimitiveRoot.coe_units_iff.2 ?_⟩
  have := IsPrimitiveRoot.orderOf x
  rwa [hx] at this

theorem exists_primitiveRoot_three {K : Type} [Field K] [Finite K]
    (hdvd : 3 ∣ Nat.card K - 1) : ∃ ζ : Kˣ, IsPrimitiveRoot ζ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd' : 3 ∣ Nat.card Kˣ := by rw [Nat.card_units]; exact hdvd
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 hdvd'
  refine ⟨z, ?_⟩
  have := IsPrimitiveRoot.orderOf z
  rwa [hz] at this

theorem isPrimitiveRoot_neg_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsPrimitiveRoot (-1 : F) 2 := by
  have hne : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  refine ⟨by norm_num, fun l hl => ?_⟩
  have := (neg_one_pow_eq_one_iff_even hne).1 hl
  exact even_iff_two_dvd.1 this

section

open Matrix
variable {F : Type} [Field F]

theorem isPrimitiveRoot_of_pow_three {w : F} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) :
    IsPrimitiveRoot w 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← orderOf_eq_prime hw3 hw1]
  exact IsPrimitiveRoot.orderOf w

end

section

open Subgroup Matrix
variable {K : Type*} [Field K]

theorem exists_isPrimitiveRoot_three [Finite K] (hK : Nat.card K = 4) :
    ∃ ζ : K, IsPrimitiveRoot ζ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rw [h])
  refine ⟨(x : K), IsPrimitiveRoot.coe_units_iff.2 ?_⟩
  have := IsPrimitiveRoot.orderOf x
  rwa [hx] at this

end

section

open scoped Classical
variable {L : Type} [Field L] {ζ : L}

theorem mu3_cases (hζ : IsPrimitiveRoot ζ 3) {u : L} (hu : u ^ 3 = 1) :
    u = 1 ∨ u = ζ ∨ u = ζ ^ 2 := by
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  interval_cases i
  · exact Or.inl (pow_zero ζ)
  · exact Or.inr (Or.inl (pow_one ζ))
  · exact Or.inr (Or.inr rfl)

theorem ne_one_of_prim (hζ : IsPrimitiveRoot ζ 3) : ζ ≠ 1 :=
  hζ.ne_one (by norm_num)

theorem sq_ne_one_of_prim (hζ : IsPrimitiveRoot ζ 3) : ζ ^ 2 ≠ 1 :=
  hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)

end

section

variable {K : Type} [Field K]

theorem exists_pow_lt_five {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ 5) {u : Kˣ} (hu : u ^ 5 = 1) :
    ∃ m < 5, ζ ^ m = u := by
  have hζK : IsPrimitiveRoot (ζ : K) 5 := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hu' : (u : K) ^ 5 = 1 := by
    have := congrArg (fun w : Kˣ => (w : K)) hu
    simpa using this
  obtain ⟨m, hm, hmu⟩ := hζK.eq_pow_of_pow_eq_one hu'
  exact ⟨m, hm, Units.ext (by simpa using hmu)⟩

end

section

lemma lk0xpa1_zeta_pow_inj {K : Type} [Field K] {p : ℕ} [NeZero p]
    {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (fun k : ZMod p => ζ ^ k.val) := by
  intro a b hab
  apply ZMod.val_injective p
  have hmod : a.val ≡ b.val [MOD p] := by
    have h := (pow_eq_pow_iff_modEq (x := ζ)).mp hab
    rwa [← hζ.eq_orderOf] at h
  exact hmod.eq_of_lt_of_lt (ZMod.val_lt a) (ZMod.val_lt b)

section

open Matrix
variable {F : Type} [Field F] {p : ℕ} [NeZero p] {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ p)

include hζ in
theorem lfc_mem_zpowers {z : Fˣ} (hz : z ^ p = 1) : z ∈ Subgroup.zpowers ζ := by
  rw [hζ.zpowers_eq]
  exact (mem_rootsOfUnity p z).mpr hz

end

section

open Matrix Multiplicative
variable {p : ℕ} {K : Type} [Field K]

theorem ne_inv_of_isPrimitiveRoot {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime)
    (hp2 : p ≠ 2) : ζ ≠ ζ⁻¹ := by
  intro h
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  have h2 : ζ ^ 2 = 1 := by
    have hmul : ζ * ζ = 1 := by
      simpa only [← h] using mul_inv_cancel₀ hζ0
    simpa [pow_two] using hmul
  have hdvd : p ∣ 2 := (hζ.pow_eq_one_iff_dvd 2).mp h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
  · exact hp.ne_one h1
  · exact hp2 h1

end

end

end CFSG
