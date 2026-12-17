module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.RingTheory.RootsOfUnity.Basic`

Lemmas about notions from `Mathlib.RingTheory.RootsOfUnity.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem pow3_pi {ι : Type} {K' : Type} [Field K'] (x : ι → rootsOfUnity 3 K') : x ^ 3 = 1 := by
  funext j
  apply Subtype.ext
  have hj := (mem_rootsOfUnity 3 ((x j : rootsOfUnity 3 K') : K'ˣ)).1 (x j).2
  simpa using hj

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
theorem natCard_rootsOfUnity_eq {r : ℕ} (hr : r.Prime) (hrq : r ∣ Nat.card K - 1) :
    Nat.card (rootsOfUnity r K) = r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  obtain ⟨m, hm⟩ := hrq
  have hK2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  refine ⟨((g ^ m : Kˣ) : K), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf,
    orderOf_pow_of_dvd hm0 (by rw [hord, hm]; exact Dvd.intro_left r rfl), hord, hm]
  exact Nat.mul_div_cancel r (Nat.pos_of_ne_zero hm0)

end

section

variable {K : Type} [Field K] [Finite K]

theorem card_rootsOfUnity_eq {p : ℕ} [hp : Fact p.Prime] (hpq : p ∣ Nat.card K - 1) :
    Nat.card (rootsOfUnity p K) = p := by
  have h : p ∣ Nat.card Kˣ := by rwa [Nat.card_units]
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) p h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsPrimitiveRoot.iff_orderOf.2 hζ).card_rootsOfUnity'

end

section

theorem card_rootsOfUnity_prime {p : ℕ} {F : Type} [Field F] [Finite F]
    (hp : p.Prime) (hdvd : p ∣ Nat.card F - 1) :
    Nat.card (rootsOfUnity p F) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd' : p ∣ Nat.card Fˣ := by rwa [Nat.card_units F]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd'
  have hxroot : x ∈ rootsOfUnity p F := by
    rw [mem_rootsOfUnity, ← hx]
    exact pow_orderOf_eq_one x
  have hle : Subgroup.zpowers x ≤ rootsOfUnity p F := Subgroup.zpowers_le.mpr hxroot
  have hge : Nat.card (rootsOfUnity p F) ≤ Nat.card (Subgroup.zpowers x) := by
    rw [Nat.card_zpowers, hx]
    exact card_rootsOfUnity F p
  have heq : Subgroup.zpowers x = rootsOfUnity p F := Subgroup.eq_of_le_of_card_ge hle hge
  rw [← heq, Nat.card_zpowers, hx]

theorem card_rootsOfUnity_three {K : Type} [Field K] [Finite K] (h3 : 3 ∣ Nat.card K - 1) :
    Nat.card (rootsOfUnity 3 K) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rwa [Nat.card_units])
  exact (IsPrimitiveRoot.iff_orderOf.mpr hζ).card_rootsOfUnity'

theorem natCard_rootsOfUnity_eq_gcd {K : Type*} [Field K] [Finite K] (n : ℕ) :
    Nat.card (rootsOfUnity n K) = Nat.gcd (Nat.card K - 1) n := by
  have : rootsOfUnity n K = (powMonoidHom n : Kˣ →* Kˣ).ker := by
    ext x
    rw [mem_rootsOfUnity, MonoidHom.mem_ker, powMonoidHom_apply]
  rw [this, IsCyclic.card_powMonoidHom_ker, Nat.card_units]

section

open Matrix
variable {K : Type} [Field K]

theorem rootsOfUnity_pow_eq_one {r : ℕ} (x : rootsOfUnity r K) : x ^ r = 1 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
  exact (mem_rootsOfUnity r (x : Kˣ)).mp x.2

end

end

end CFSG
