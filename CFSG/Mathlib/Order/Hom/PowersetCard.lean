module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.NormNum.Prime
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Shared.Mathlib.FieldTheory.Finite.Basic_2
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Supplementary lemmas for `Mathlib.Order.Hom.PowersetCard`

Lemmas about notions from `Mathlib.Order.Hom.PowersetCard` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideI23x_exists_ne_zero_one {K : Type} [Field K] [Finite K] {f : ℕ}
    (hK : Nat.card K = 2 ^ f) (hf : 2 ≤ f) : ∃ s : K, s ≠ 0 ∧ s ≠ 1 := by
  by_contra! h
  have hsurj : Function.Surjective fun b : Bool => if b then (1 : K) else 0 := by
    intro s
    by_cases hs : s = 0
    · exact ⟨false, by simp [hs]⟩
    · exact ⟨true, by simp [h s hs]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [hK, show Nat.card Bool = 2 by simp] at hle
  have : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  omega

theorem card_units_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    Nat.card Kˣ = 3 := by
  have h1 : Nat.card Kˣ = Nat.card K - 1 := by
    classical
    have : Fintype K := Fintype.ofFinite K
    simpa [Nat.card_eq_fintype_card] using Fintype.card_units K
  rw [h1, hK]

theorem cube_eq_one_imp {K : Type} [Field K] [Finite K]
    (hK : Nat.card K % 3 = 2) {r : K} (hr : r ^ 3 = 1) : r = 1 := by
  have := Fintype.ofFinite K
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hcard : Fintype.card K = 3 * (Nat.card K / 3) + 2 := by
    rw [← Nat.card_eq_fintype_card]
    omega
  have hpow := FiniteField.pow_card r
  rw [hcard, pow_add, pow_mul, hr, one_pow, one_mul] at hpow
  have h2 : r * (r - 1) = 0 := by linear_combination hpow
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hr0)

theorem eq_one_of_ne_zero_of_card_eq_two {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 2)
    {c : K} (hc : c ≠ 0) : c = 1 := by
  have h1 : Nat.card Kˣ = 1 := by rw [Nat.card_units, hK]
  have : Subsingleton Kˣ := (Nat.card_eq_one_iff_unique.mp h1).1
  exact congrArg Units.val (Subsingleton.elim (Units.mk0 c hc) 1)

theorem eq_one_of_pow_three_eq_one {K : Type} [Field K] [Finite K]
    (h3 : ¬ 3 ∣ Nat.card K - 1) {r : K} (hr : r ^ 3 = 1) : r = 1 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  set u : Kˣ := Units.mk0 r hr0
  have hu : u ^ 3 = 1 := Units.ext (by simp [u, hr])
  have hord : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu
  have hord' : orderOf u ∣ Nat.card Kˣ := orderOf_dvd_natCard u
  rw [Nat.card_units] at hord'
  rcases (Nat.dvd_prime Nat.prime_three).1 hord with h1 | h1
  · have : u = 1 := orderOf_eq_one_iff.mp h1
    exact congrArg Units.val this
  · exact absurd (h1 ▸ hord') h3

theorem eq_zero_or_eq_one_of_card {F : Type} [Field F] (hF : Nat.card F = 2) (c : F) :
    c = 0 ∨ c = 1 := by
  by_contra! h
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : F)).mp hF
  exact h.2 ((hy c h.1).trans (hy 1 one_ne_zero).symm)

theorem eq_zero_or_one_or_neg_one {K : Type} [Field K] [Finite K]
    (h : Nat.card K = 3) (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have := Fintype.ofFinite K
  have hx : x ^ 3 = x := by
    have := FiniteField.pow_card x
    rwa [← Nat.card_eq_fintype_card, h] at this
  have h0 : x * ((x - 1) * (x + 1)) = 0 := by linear_combination hx
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inl h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))

theorem exists_cube_root_of_unity {F : Type*} [Field F] [Finite F] (h3 : 3 ∣ Nat.card F - 1) :
    ∃ τ : F, τ ^ 3 = 1 ∧ τ ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 3 (by rw [Nat.card_units]; exact h3)
  refine ⟨u, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  · intro h
    have h1 : u = 1 := Units.ext h
    rw [h1, orderOf_one] at hu
    norm_num at hu

theorem exists_cube_root_unit {K : Type} [Field K] [Finite K] (h : Nat.card K = 4) :
    ∃ ω : Kˣ, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card Kˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, h]
  have hnt : Nontrivial Kˣ := Fintype.one_lt_card_iff_nontrivial.1 (by rw [hcard]; norm_num)
  obtain ⟨ω, hω⟩ := exists_ne (1 : Kˣ)
  refine ⟨ω, ?_, hω⟩
  rw [← hcard]
  exact pow_card_eq_one

theorem exists_finset_card_four' {F : Type} [Field F] [Finite F] (h : 4 ≤ Nat.card F) :
    ∃ s : Finset F, s.card = 4 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := 4)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h)
  exact ⟨s, hs⟩

theorem exists_ne_zero_ne_one' {E : Type} [Field E] [Finite E] (hE : 2 < Nat.card E) :
    ∃ κ : E, κ ≠ 0 ∧ κ ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hsub : (Set.univ : Set E) ⊆ {0, 1} := by
    intro κ _
    by_cases h : κ = 0
    · simp [h]
    · simp [hcon κ h]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair zero_ne_one, Set.ncard_univ] at this
  omega

theorem exists_ne_zero_ne_one_of_card_four {K : Type} [Field K] (hK : Nat.card K = 4) :
    ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set K) ⊆ ({0, 1} : Set K) := fun x _ => by
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (h x hx)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ, hK, Set.ncard_pair zero_ne_one] at h1
  norm_num at h1

theorem exists_ne_zero_ne_one_of_three_le {K : Type} [Field K] (hK : 3 ≤ Nat.card K) :
    ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  by_contra! h
  have hs : Function.Surjective fun b : Bool => if b then (1 : K) else 0 := fun t => by
    by_cases ht : t = 0
    · exact ⟨false, by simp [ht]⟩
    · exact ⟨true, by simp [h t ht]⟩
  have := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

theorem exists_ne_zero_ne_one_of_three_le_card {K : Type} [Field K] [Finite K]
    (h : 3 ≤ Nat.card K) : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  by_contra! hc
  have hsurj : Function.Surjective fun b : Bool => if b then (1 : K) else 0 := by
    intro s
    by_cases hs : s = 0
    · exact ⟨false, by simp [hs]⟩
    · exact ⟨true, by simp [hc s hs]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [show Nat.card Bool = 2 by simp] at hle
  omega

theorem exists_ne_zero_one_of_card_four {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 := by
  have : Nontrivial Kˣ :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units, hK]; omega)
  obtain ⟨u, hu⟩ := exists_ne (1 : Kˣ)
  exact ⟨u, u.ne_zero, fun h => hu (Units.ext h)⟩

theorem exists_ne_zero_sq_ne_one {F₀ : Type} [Field F₀] [Finite F₀] (h4 : 4 ≤ Nat.card F₀) :
    ∃ a : F₀, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  obtain ⟨x, hx⟩ : IsCyclic F₀ˣ := by infer_instance
  refine ⟨x, Units.ne_zero x, fun h ↦ ?_⟩
  grw [Nat.card_eq_card_units_add_one F₀, ← orderOf_eq_card_of_forall_mem_zpowers hx,
    orderOf_le_of_pow_eq_one zero_lt_two (Units.ext <| by simpa using h)] at h4
  omega

theorem exists_not_cube {K : Type} [Field K] [Finite K] (h3 : 3 ∣ Nat.card K - 1) :
    ∃ μ : Kˣ, ∀ c : Kˣ, c ^ 3 ≠ μ := by
  by_contra hall
  push Not at hall
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsurj : Function.Surjective (powMonoidHom 3 : Kˣ →* Kˣ) := fun μ => hall μ
  have hinj : Function.Injective (powMonoidHom 3 : Kˣ →* Kˣ) :=
    Finite.injective_iff_surjective.2 hsurj
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rwa [Nat.card_units])
  have hx3 : x ^ 3 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hx1 : x = 1 := hinj (by simpa using hx3)
  rw [hx1, orderOf_one] at hx
  omega

theorem exists_not_fixed {k : Type} [Field k] [Finite k] {ℓ : ℕ} (hℓ : 1 < ℓ)
    (hk : Nat.card k = ℓ ^ 2) : ∃ u : k, u ^ ℓ ≠ u := by
  classical
  by_contra h
  push Not at h
  have := Fintype.ofFinite k
  have hcard : Fintype.card k = ℓ ^ 2 := by rw [← Nat.card_eq_fintype_card, hk]
  have hdeg : (Polynomial.X ^ ℓ - Polynomial.X : Polynomial k).natDegree = ℓ :=
    Polynomial.natDegree_X_pow_sub_X hℓ
  have hne : (Polynomial.X ^ ℓ - Polynomial.X : Polynomial k) ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : (Finset.univ : Finset k).val ⊆
      (Polynomial.X ^ ℓ - Polynomial.X : Polynomial k).roots := fun u _ => by
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, h u, sub_self]
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_univ, hcard, hdeg] at this
  nlinarith

theorem exists_not_isSquare_unit (K : Type*) [Field K] [Finite K]
    (hK : Odd (Nat.card K)) : ∃ a : Kˣ, ¬ IsSquare a := by
  have : Fintype K := Fintype.ofFinite K
  have hchar : ringChar K ≠ 2 := by
    intro h
    have h2 := (FiniteField.even_card_iff_char_two (F := K)).mp h
    rw [← Nat.card_eq_fintype_card] at h2
    exact Nat.not_even_iff_odd.mpr hK (Nat.even_iff.mpr h2)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  refine ⟨Units.mk0 a ha0, fun ⟨v, hv⟩ => ha ⟨v, ?_⟩⟩
  have h := congrArg Units.val hv
  simpa using h

theorem exists_omega_of_card {F : Type} [Field F] [Finite F] {n : ℕ} (hF : Nat.card F = 2 ^ n)
    (hn : Even n) : ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m, rfl⟩ := hn
  have h3 : 3 ∣ Fintype.card Fˣ := by
    have e : 2 ^ (m + m) = 4 ^ m := by rw [← two_mul, pow_mul]; norm_num
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hF, e]
    have h : 1 ≡ 4 ^ m [MOD 3] := by
      have := (show 1 ≡ 4 [MOD 3] by decide).pow m
      rwa [one_pow] at this
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : (u : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : F) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  refine ⟨u, ?_⟩
  have h : ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0 := by linear_combination hu3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) hu1
  · exact h

theorem exists_orderThree_ne_one (K : Type) [Field K] [Finite K] (h : 3 ∣ Nat.card K - 1) :
    ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Nat.card Kˣ := by
    rw [Nat.card_units]
    exact h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 hd
  refine ⟨g, ?_, ?_⟩
  · have := pow_orderOf_eq_one g
    rw [hg] at this
    simpa using congrArg Units.val this
  · intro h1
    have : g = 1 := Units.ext h1
    rw [this, orderOf_one] at hg
    norm_num at hg

theorem exists_prim_three {F : Type} [Field F] [Finite F] (h3 : 3 ∣ Nat.card F - 1) :
    ∃ ω : Fˣ, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_units]
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 3 (hcard ▸ h3)
  refine ⟨ω, ?_, ?_⟩
  · rw [← hω]
    exact pow_orderOf_eq_one ω
  · intro h1
    rw [h1, orderOf_one] at hω
    omega

theorem exists_two_sq_eq_neg_one (F : Type) [Field F] [Finite F] (hodd : Odd (Nat.card F)) :
    ∃ a b : F, a ^ 2 + b ^ 2 = -1 := by
  classical
  have := Fintype.ofFinite F
  have hcard : Fintype.card F % 2 = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mp hodd
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := (Polynomial.X ^ 2 : Polynomial F))
    (g := (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial F)) (by simp)
    (by rw [Polynomial.degree_X_pow_add_C (by norm_num)]; simp) hcard
  refine ⟨a, b, ?_⟩
  simp at h
  linear_combination h

theorem exists_unit_pow_succ_eq_one (K : Type) [Field K] [Finite K] (q : ℕ)
    (hK : Nat.card K = q ^ 2) (hq : 5 ≤ q) :
    ∃ t : Kˣ, (t : K) ^ (q + 1) = 1 ∧ (t : K) ^ 4 ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hK]
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [Nat.one_le_pow 2 q (by omega), (by omega : 1 ≤ q)]
    ring
  have hdvd : (q - 1) ∣ orderOf g := by
    rw [hord, hfac]
    exact dvd_mul_right _ _
  have hto : orderOf (g ^ (q - 1)) = q + 1 := by
    rw [orderOf_pow_of_dvd (by omega) hdvd, hord, hfac]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨g ^ (q - 1), ?_, ?_⟩
  · have h1 := pow_orderOf_eq_one (g ^ (q - 1))
    rw [hto] at h1
    have h2 := congrArg Units.val h1
    simpa using h2
  · intro h4
    have h5 : (g ^ (q - 1)) ^ 4 = 1 := Units.ext (by simpa using h4)
    have h6 := orderOf_dvd_of_pow_eq_one h5
    rw [hto] at h6
    have h7 := Nat.le_of_dvd (by norm_num) h6
    omega

theorem exists_units_sq_ne_one {K : Type} [Field K] [Finite K] (hK : 4 ≤ Nat.card K) :
    ∃ u : Kˣ, (u : K) ^ 2 ≠ 1 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1, -1} : Finset K)) (t := Finset.univ) (by
      calc ({0, 1, -1} : Finset K).card ≤ 3 := Finset.card_le_three
        _ < Finset.univ.card := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨h0, h1, hm1⟩ := hx
  refine ⟨Units.mk0 x h0, fun h => ?_⟩
  rw [Units.val_mk0, sq] at h
  rcases mul_self_eq_one_iff.1 h with h' | h'
  · exact h1 h'
  · exact hm1 h'

theorem fieldAut_subsingleton {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Subsingleton (K ≃+* K) := by
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hK]
  classical
  have h01 : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    by_contra hx
    push Not at hx
    have h3 : ({0, 1, x} : Finset K).card = 3 :=
      Finset.card_eq_three.mpr ⟨0, 1, x, zero_ne_one, hx.1.symm, hx.2.symm, rfl⟩
    have := Finset.card_le_univ ({0, 1, x} : Finset K)
    omega
  refine ⟨fun σ τ => RingEquiv.ext fun x => ?_⟩
  rcases h01 x with rfl | rfl <;> simp

theorem five_ne_zero_of_dvd {K : Type} [Field K] [Finite K] (hpK : 5 ∣ Nat.card K - 1) :
    (5 : K) ≠ 0 := by
  intro h
  obtain ⟨ℓ, hℓ⟩ := CharP.exists K
  have hℓp : ℓ.Prime := CharP.char_is_prime K ℓ
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, -, hm⟩ := FiniteField.card K ℓ
  have hdvd : ℓ ∣ 5 := (CharP.cast_eq_zero_iff K ℓ 5).mp (by exact_mod_cast h)
  have hℓ5 : ℓ = 5 := (Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_five).mp hdvd
  subst hℓ5
  have h1 : 5 ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card, hm]
    exact dvd_pow_self 5 m.ne_zero
  have h2 : 5 ∣ Nat.card K - (Nat.card K - 1) := Nat.dvd_sub h1 hpK
  have h3 : Nat.card K - (Nat.card K - 1) = 1 := by
    have := Finite.one_lt_card (α := K)
    omega
  rw [h3] at h2
  exact absurd (Nat.le_of_dvd one_pos h2) (by norm_num)

theorem four_le_card_of_odd {F : Type} [Field F] [Finite F] (hodd : Odd (Nat.card F))
    (h3 : Nat.card F ≠ 3) : 4 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨m, hm⟩ := hodd
  omega

theorem kaQ3I_pow_three {F : Type} [Field F] [Finite F] (hcard : Nat.card F = 3) (x : F) :
    x ^ 3 = x := by
  have := Fintype.ofFinite F
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hcard] at h

theorem kl3cls_elems {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 3)
    (c : K) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have hcard_units : Nat.card Kˣ = 2 := by
    rw [Nat.card_units, hK]
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    have hc2 : c ^ 2 = 1 := by
      have hpow : (Units.mk0 c hc : Kˣ) ^ Nat.card Kˣ = 1 := pow_card_eq_one'
      rw [hcard_units] at hpow
      simpa [Units.val_mk0] using congrArg (fun u : Kˣ => (u : K)) hpow
    have hfac : (c - 1) * (c + 1) = 0 := by
      have h2 : (c - 1) * (c + 1) = c ^ 2 - 1 := by ring
      rw [h2, hc2, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem natCard_units_eq (F : Type) [Field F] [Finite F] : Nat.card Fˣ = Nat.card F - 1 := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

theorem nb_two_ne_zero_of_odd_card {F : Type*} [Field F] [Finite F] (hodd : Odd (Nat.card F)) :
    (2 : F) ≠ 0 := by
  have := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := fun h => by
    have h1 := FiniteField.even_card_of_char_two h
    rw [Nat.card_eq_fintype_card] at hodd
    have h2 := Nat.odd_iff.1 hodd
    omega
  exact Ring.two_ne_zero hF

theorem not_isSquare_neg_one_of_card_seven {K : Type} [Field K] [Finite K] (hK : Nat.card K = 7) :
    ¬ IsSquare (-1 : K) := by
  have : Fintype K := Fintype.ofFinite K
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hK]
  decide

theorem one_add_one_of_card_two_pow {K : Type} [Field K] [Finite K] {f : ℕ}
    (hK : Nat.card K = 2 ^ f) : (1 : K) + 1 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype K := Fintype.ofFinite K
  have hc : CharP K 2 := charP_of_card_eq_prime_pow (f := f) (by
    rw [← Nat.card_eq_fintype_card, hK])
  have : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
  simpa [one_add_one_eq_two] using this

theorem one_le_of_card_eq_pow {K : Type} [Field K] [Finite K] {p f : ℕ} (hK : Nat.card K = p ^ f) :
    1 ≤ f := by
  rcases Nat.eq_zero_or_pos f with h0 | h0
  · rw [h0, pow_zero] at hK
    exact absurd hK (Finite.one_lt_card).ne'
  · exact h0

theorem one_le_of_card_field {K : Type} [Field K] [Finite K] {n : ℕ} (h : Nat.card K = 2 ^ n) :
    1 ≤ n := by
  by_contra h0
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [h, show n = 0 by omega, pow_zero] at h1
  exact lt_irrefl _ h1

theorem orth_exists_ne_zero_one (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) :
    ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun b : Bool => cond b (1 : K) 0) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨false, by simp [hx]⟩
    · exact ⟨true, by simp [h x hx]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hB : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  omega

theorem pow_four_eq_self_of_card_four {k : Type} [Field k] (hk : Nat.card k = 4) (x : k) : x ^ 4 = x := by
  have hfin : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype k := Fintype.ofFinite k
  have := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hk] at this

theorem pow_natCard {K : Type} [Field K] [Finite K] (c : K) : c ^ Nat.card K = c := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card c

theorem pow_three_eq_one_of_card_four {K : Type} [Field K] (hK : Nat.card K = 4) {l : K}
    (hl : l ≠ 0) : l ^ 3 = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one l hl
  rw [← Nat.card_eq_fintype_card, hK] at h
  simpa using h

theorem pow_three_eq_one_of_four {K : Type} [Field K] [Finite K] (hK : Nat.card K = (2 ^ 1) ^ 2)
    {c : K} (hc : c ≠ 0) : c ^ 3 = 1 := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, hK]
    norm_num
  have h := FiniteField.pow_card_sub_one_eq_one c hc
  rw [hcard] at h
  simpa using h

theorem pow_three_ne {K : Type} [Field K] [Finite K] (h9 : ¬ 9 ∣ Nat.card K - 1) {ε : K}
    (hε : ε ^ 3 = 1) (hε1 : ε ≠ 1) (μ : K) : μ ^ 3 ≠ ε := by
  intro hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [← hμ] at hε
    norm_num at hε
  set u : Kˣ := Units.mk0 μ hμ0 with hu
  have hu9 : u ^ 9 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
      show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, hμ, hε]
  have hcardU : Nat.card Kˣ = Nat.card K - 1 := by
    classical
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hd1 : orderOf u ∣ 3 ^ 2 := orderOf_dvd_of_pow_eq_one (by simpa using hu9)
  have hd2 : orderOf u ∣ Nat.card K - 1 := hcardU ▸ orderOf_dvd_natCard u
  obtain ⟨k, hk, hke⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd1
  have hk2 : k ≠ 2 := by
    rintro rfl
    rw [hke] at hd2
    exact h9 (by simpa using hd2)
  have hu3 : u ^ 3 = 1 := by
    have : orderOf u ∣ 3 := by
      rw [hke]
      interval_cases k
      · simp
      · simp
      · exact absurd rfl hk2
    exact orderOf_dvd_iff_pow_eq_one.mp this
  apply hε1
  rw [← hμ]
  have := congrArg Units.val hu3
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this

theorem ringEquiv_apply_eq {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    (σ : K ≃+* K) (x : K) : σ x = x := by
  classical
  have := Fintype.ofFinite K
  have hx : x ^ 2 = x := by
    have h1 := FiniteField.pow_card x
    rwa [← Nat.card_eq_fintype_card, hK] at h1
  have h01 : x = 0 ∨ x = 1 := by
    have h2 : x * (x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with rfl | rfl
  · exact map_zero σ
  · exact map_one σ

theorem ringEquiv_eq_refl_of_card_two {k : Type} [Field k] (hk : Nat.card k = 2) (ψ : k ≃+* k) :
    ψ = RingEquiv.refl k := by
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hk]; norm_num)
  refine RingEquiv.ext fun c => ?_
  by_cases hc : c = 0
  · rw [hc, map_zero]
    rfl
  · have : Fintype k := Fintype.ofFinite k
    have h01 : ∀ x : k, x = 0 ∨ x = 1 := by
      intro x
      have hx : x ^ 2 = x := by
        have := FiniteField.pow_card x
        rwa [← Nat.card_eq_fintype_card, hk] at this
      have h' : x * (x - 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 h' with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    rcases h01 c with h | h
    · exact absurd h hc
    · rw [h, map_one]
      rfl

theorem sigma_sigma_of_card {K : Type} [Field K] [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2)
    {σ : K ≃+* K} (hσ : ∀ c, σ c = c ^ q) (c : K) : σ (σ c) = c := by
  have : Fintype K := Fintype.ofFinite K
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem subsingleton_ringEquiv_of_card_two {K : Type} [Field K] (hK : Nat.card K = 2) :
    Subsingleton (K ≃+* K) := by
  have h : ∀ x : K, x = 0 ∨ x = 1 := fun x => by
    by_cases hx : x = 0
    · exact Or.inl hx
    · obtain ⟨u, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : K)).1 hK
      exact Or.inr ((huniq x hx).trans (huniq 1 one_ne_zero).symm)
  refine ⟨fun σ τ => RingEquiv.ext fun x => ?_⟩
  rcases h x with rfl | rfl <;> simp

theorem three_eq_zero_of_card {k : Type} [Field k] [Finite k] (hk : Nat.card k = 3) : (3 : k) = 0 := by
  have : Fintype k := Fintype.ofFinite k
  have h := Nat.cast_card_eq_zero k
  rw [Fintype.card_eq_nat_card, hk] at h
  exact_mod_cast h

theorem three_le_card_of_odd {K : Type} [Field K] [Finite K] (hodd : Odd (Nat.card K)) :
    3 ≤ Nat.card K := by
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨k, hk⟩ := hodd
  omega

theorem three_ne_zero_of_not_dvd_card {K : Type} [Field K] [Finite K]
    (h : ¬ 3 ∣ Nat.card K) : (3 : K) ≠ 0 := by
  intro h0
  have h1 : (3 : ℕ) • (1 : K) = 0 := by simpa using h0
  have hdvd : addOrderOf (1 : K) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h1
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1' | h3'
  · exact one_ne_zero (AddMonoid.addOrderOf_eq_one_iff.1 h1')
  · apply h
    rw [← h3']
    exact addOrderOf_dvd_natCard _

theorem three_not_dvd_card {K : Type} [Field K] [Finite K] (h3 : (3 : K) ≠ 0) :
    ¬ 3 ∣ Nat.card K := by
  intro hdvd
  have := Fintype.ofFinite K
  have : Fact (Nat.Prime (ringChar K)) := ⟨CharP.char_is_prime K (ringChar K)⟩
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hcard] at hdvd
  have h3p : 3 ∣ ringChar K := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  have heq : 3 = ringChar K := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3p
  apply h3
  have hc : ((3 : ℕ) : K) = 0 := by
    rw [heq]
    exact CharP.cast_eq_zero K (ringChar K)
  simpa using hc

theorem two_eq_zero_of_card_four {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    (2 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := 2) (hF.trans (by norm_num))
  exact_mod_cast CharP.cast_eq_zero K 2

theorem two_le_of_card_sq {K : Type} [Field K] [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    2 ≤ q := by
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [hK] at h1
  by_contra h
  interval_cases q <;> simp at h1

theorem two_ne_zero_of_card_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 3) :
    (2 : K) ≠ 0 := by
  have h3 : (3 : K) = 0 := by
    have h := card_nsmul_eq_zero' (G := K) (x := (1 : K))
    rw [hK, Nat.smul_one_eq_cast] at h
    simpa using h
  have h21 : (2 : K) + 1 = 0 := by
    rw [show (2 : K) + 1 = 3 by norm_num, h3]
  intro h2
  rw [h2, zero_add] at h21
  exact one_ne_zero h21

theorem two_ne_zero_of_odd_card' {F : Type} [Field F] [Finite F] (hodd : Odd (Nat.card F)) : (2 : F) ≠ 0 := by
  refine Ring.two_ne_zero fun h => ?_
  have := Fintype.ofFinite F
  have h1 : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h
  rw [← Nat.card_eq_fintype_card] at h1
  have := Nat.odd_iff.mp hodd
  omega

theorem unit_eq_one_of_card_two {F : Type} [Field F] [Finite F] (h : Nat.card F = 2)
    (u : Fˣ) : u = 1 := by
  have h1 : Nat.card Fˣ = 1 := by rw [Nat.card_units, h]
  have := (Nat.card_eq_one_iff_unique.1 h1).1
  exact Subsingleton.elim _ _

section

open Matrix
variable {F : Type} [Field F]

theorem sq_sq_eq [Finite F] (h4 : Nat.card F = 4) (c : F) : (c ^ 2) ^ 2 = c := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card, h4]
  have := FiniteField.pow_card c
  rw [hcard] at this
  rw [← pow_mul]
  exact this

end

section

open Matrix
variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

omit [DecidableEq F] [CharP F 2] in
theorem exists_fifth_root_ne_one [Finite F] (hF : Nat.card F = 16) :
    ∃ ζ : F, ζ ^ 5 = 1 ∧ ζ ≠ 1 := by
  have : Fintype F := Fintype.ofFinite F
  have : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hcard : Nat.card Fˣ = 15 := by
    rw [Nat.card_units, hF]
  have h5 : 5 ∣ Nat.card Fˣ := by rw [hcard]; norm_num
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 5 h5
  refine ⟨(u : F), ?_, ?_⟩
  · have h1 : u ^ 5 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  · intro h
    have h' : u = 1 := Units.ext h
    rw [h', orderOf_one] at hu
    norm_num at hu

end

section

open Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem card_cubeRoots_le : Nat.card {y : F // y ^ 3 = 1} ≤ 3 := by
  classical
  have h : Nat.card {y : F // y ^ 3 = 1} = (Polynomial.nthRootsFinset 3 (1 : F)).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
      (Polynomial.mem_nthRootsFinset (by norm_num) (1 : F)).symm)
  rw [h, Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 1)

theorem exists_seventh_root (hF : Nat.card F = 64) : ∃ l : F, l ^ 7 = 1 ∧ l ≠ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : 7 ∣ Nat.card Fˣ := by rw [Nat.card_units, hF]; norm_num
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 7 h
  refine ⟨(u : F), ?_, fun h1 => ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  · have : u = 1 := Units.ext h1
    rw [this, orderOf_one] at hu
    omega

end

section

open Matrix
variable {F : Type} [Field F] [Finite F] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP F p] (hF : Nat.card F = (p ^ f) ^ 2)

end

section

open Matrix
variable {K : Type} [Field K]

theorem exists_cubeRoot [Finite K] (hK : Nat.card K = 4) : ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have hu : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  have : Nontrivial Kˣ := by
    rw [← Finite.one_lt_card_iff_nontrivial, hu]
    norm_num
  obtain ⟨u, hu1⟩ := exists_ne (1 : Kˣ)
  refine ⟨u, ?_, fun h => hu1 (Units.ext h)⟩
  have h3 : u ^ 3 = 1 := by rw [← hu]; exact pow_card_eq_one'
  have := congrArg Units.val h3
  rwa [Units.val_pow_eq_pow_val, Units.val_one] at this

theorem exists_sqrt_neg_one [Finite K] (hK : Nat.card K = 9) : ∃ i : K, i * i = -1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hsq : IsSquare (-1 : K) := by
    rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hK]
    norm_num
  obtain ⟨r, hr⟩ := hsq
  exact ⟨r, hr.symm⟩

theorem ringHom_eq_id_or_sq [Finite K] (hK : Nat.card K = 4) (σ : K →+* K) :
    (∀ c, σ c = c) ∨ ∀ c, σ c = c ^ 2 := by
  have h3 : ∀ s : Kˣ, s ^ 3 = 1 := fun s => by
    have h := pow_card_eq_one' (G := Kˣ) (x := s)
    rw [Nat.card_units, hK] at h
    exact h
  have hc3 : ∀ c : K, c ≠ 0 → c ^ 3 = 1 := fun c hc0 => by
    have h := congrArg Units.val (h3 (Units.mk0 c hc0))
    simpa using h
  have hdich : ∀ c : K, c ≠ 0 → c ≠ 1 → σ c = c ∨ σ c = c ^ 2 := by
    intro c hc0 hc1
    have hq : c ^ 2 + c + 1 = 0 := by
      have : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination hc3 c hc0
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc1)
    have hy : σ c ^ 2 + σ c + 1 = 0 := by
      have := congrArg σ hq
      simpa using this
    have : (σ c - c) * (σ c - c ^ 2) = 0 := by
      linear_combination hy - σ c * hq + hc3 c hc0
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  by_cases hex : ∃ c : K, c ≠ 0 ∧ c ≠ 1 ∧ σ c = c
  · obtain ⟨c₀, h0, h1, hσ0⟩ := hex
    left
    intro c
    by_cases hc : c = 0
    · rw [hc, map_zero]
    have hord : orderOf (Units.mk0 c₀ h0) = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp
          (orderOf_dvd_of_pow_eq_one (h3 (Units.mk0 c₀ h0))) with h | h
      · exfalso
        have := congrArg Units.val (orderOf_eq_one_iff.mp h)
        exact h1 (by simpa using this)
      · exact h
    have htop : Subgroup.zpowers (Units.mk0 c₀ h0) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, Nat.card_units, hK])
    have hmem : Units.mk0 c hc ∈ Submonoid.powers (Units.mk0 c₀ h0) :=
      mem_powers_iff_mem_zpowers.mpr (htop ▸ Subgroup.mem_top _)
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp hmem
    have hck : c = c₀ ^ k := by
      have := congrArg Units.val hk
      simpa using this.symm
    rw [hck, map_pow, hσ0]
  · right
    intro c
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, zero_pow two_ne_zero]
    by_cases hc1 : c = 1
    · rw [hc1, map_one, one_pow]
    exact (hdich c hc0 hc1).resolve_left fun h => hex ⟨c, hc0, hc1, h⟩

theorem two_ne_zero_of_card_nine [Finite K] (hK : Nat.card K = 9) : (2 : K) ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 9 := by rw [← Nat.card_eq_fintype_card, hK]
  refine Ring.two_ne_zero fun h => ?_
  have := (FiniteField.even_card_iff_char_two (F := K)).mp h
  omega

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem four_le_card_of_three_dvd [Finite K] (hq : 3 ∣ Nat.card K - 1) : 4 ≤ Nat.card K := by
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  have := Nat.le_of_dvd (by omega) hq
  omega

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] [Finite K]

omit [CharP K 2] in
theorem pow_pow_eq {m : ℕ} (hK : Nat.card K = 2 ^ (2 * m + 1)) (y : K) :
    (y ^ 2 ^ (m + 1)) ^ 2 ^ m = y := by
  have : Fintype K := Fintype.ofFinite K
  rw [← pow_mul, show 2 ^ (m + 1) * 2 ^ m = 2 ^ (2 * m + 1) by ring, ← hK,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

end

section

open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem subsingleton_units_of_natCard_eq_two (hK : Nat.card K = 2) : Subsingleton Kˣ :=
  (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_units, hK])).1

omit [Finite K] in
theorem units_eq_one_of_card_eq_two (hK : Nat.card K = 2) (u : Kˣ) : u = 1 := by
  have h1 : Nat.card Kˣ = 1 := by rw [Nat.card_units, hK]
  exact (Nat.card_eq_one_iff_unique.1 h1).1.elim u 1

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem units_pow_card_sub_one (a : Kˣ) : a ^ (Nat.card K - 1) = 1 := by
  rw [← Nat.card_units]
  exact pow_card_eq_one'

end

section

open Matrix Module
variable {F : Type} [Field F]

theorem two_ne_zero_field [Finite F] (hF4 : Nat.card F % 4 = 3) : (2 : F) ≠ 0 := by
  intro h0
  have := Fintype.ofFinite F
  have hchar : ringChar F = 2 :=
    CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h0)
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F 2
  have h2 : Nat.card F = 2 ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have h3 : 2 ∣ Nat.card F := by rw [h2]; exact dvd_pow_self 2 (by omega)
  omega

end

section

open Matrix Module
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
theorem two_le_card_field : 2 ≤ Nat.card K := Finite.one_lt_card

end

section

open Module
variable {F : Type*} [Field F]

theorem eq_zero_or_eq_one_of_card_eq_two (hF : Nat.card F = 2) (c : F) : c = 0 ∨ c = 1 := by
  obtain ⟨y, -, hy'⟩ := (Nat.card_eq_two_iff' (0 : F)).1 hF
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr ((hy' c hc).trans (hy' 1 one_ne_zero).symm)

end

section

open Module
variable {K : Type} [Field K] [Finite K]

theorem eq_one_or_eq_neg_one_of_card_three (hK : Nat.card K = 3) {x : K} (hx : x ≠ 0) :
    x = 1 ∨ x = -1 := by
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  rw [← Nat.card_eq_fintype_card, hK] at h
  have h2 : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h | h
  · left
    linear_combination h
  · right
    linear_combination h

end

section

open Subgroup
variable {K : Type} [Field K]

set_option linter.unusedSectionVars false in
theorem eq_one_of_ne_zero_of_card_two [Finite K] (hK : Nat.card K = 2) {x : K}
    (hx : x ≠ 0) : x = 1 := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  rwa [← Nat.card_eq_fintype_card, hK, show 2 - 1 = 1 from rfl, pow_one] at h

theorem exists_units_ne_one_of_three_le_card [Finite K] (hK : 3 ≤ Nat.card K) :
    ∃ κ : Kˣ, κ ≠ 1 := by
  have h2 : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  have h3 : 1 < Nat.card Kˣ := by omega
  have := Finite.one_lt_card_iff_nontrivial.mp h3
  exact exists_ne 1

set_option linter.unusedSectionVars false in
theorem pow_three_eq_one_of_natCard_eq_four [Finite K] (hK : Nat.card K = 2 ^ 2) (l : Kˣ) :
    l ^ 3 = 1 := by
  have := Fintype.ofFinite K
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  have h := FiniteField.pow_card_sub_one_eq_one (l : K) l.ne_zero
  rwa [← Nat.card_eq_fintype_card, hK] at h

theorem sixTorus_sigma_sigma {f : ℕ} (hK : Nat.card K = (2 ^ f) ^ 2) {σ : K →+* K}
    (hσ : ∀ c, σ c = c ^ 2 ^ f) (c : K) : σ (σ c) = c := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have : Fintype K := Fintype.ofFinite K
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

end

section

open Subgroup Matrix
variable {F : Type} [Field F]

theorem not_isSquare_neg_one [Finite F] (hF4 : Nat.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  have := Fintype.ofFinite F
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hF4]
  simp

end

section

open Subgroup Matrix
variable {K : Type*} [Field K]

end

section

open Subgroup Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem card_units_of_card_three (hK : Nat.card K = 3) : Nat.card Kˣ = 2 := by
  rw [Nat.card_units, hK]

end

section

open Subgroup Module
variable {K : Type} [Field K] [Finite K]

theorem exists_sq_add_sq_of_odd (hodd : Odd (Nat.card K)) (c : K) : ∃ a b : K, a ^ 2 + b ^ 2 = c := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := K)
    (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C c)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by decide) _)
    (by rw [← Nat.card_eq_fintype_card]; exact Nat.odd_iff.mp hodd)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C]
    at hab
  exact ⟨a, b, by linear_combination hab⟩

end

section

open scoped Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem frob_frob [Finite F] {a : ℕ} (hF : Nat.card F = 2 ^ (2 * a)) (t : F) :
    (t ^ 2 ^ a) ^ 2 ^ a = t := by
  have : Fintype F := Fintype.ofFinite F
  rw [← pow_mul, ← pow_add, ← two_mul, ← hF, Nat.card_eq_fintype_card, FiniteField.pow_card]

end

section

open scoped MatrixGroups
variable {E : Type} [Field E] [Finite E] [CharP E 3]

omit [CharP E 3] in
theorem pow_eight_eq_one (hE : Nat.card E = 9) {z : E} (hz : z ≠ 0) : z ^ 8 = 1 := by
  have : Fintype E := Fintype.ofFinite E
  have h1 := FiniteField.pow_card_sub_one_eq_one z hz
  rwa [← Nat.card_eq_fintype_card, hE] at h1

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

set_option autoImplicit false in
theorem ringEquiv_eq_refl_of_card_three [Finite F] (hF : Nat.card F = 3) (σ : F ≃+* F) : σ = RingEquiv.refl F := by
  refine RingEquiv.ext fun x => ?_
  have h3 : x * (x - 1) * (x + 1) = 0 := by
    have : Fintype F := Fintype.ofFinite F
    have h := FiniteField.pow_card x
    rw [← Nat.card_eq_fintype_card, hF] at h
    linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · rw [h5, map_zero]; rfl
    · rw [sub_eq_zero.mp h5, map_one]; rfl
  · rw [eq_neg_of_add_eq_zero_left h4, map_neg, map_one]; rfl

theorem units_eq_one_or_neg_one [Finite F] (hF : Nat.card F = 3) (u : Fˣ) : u = 1 ∨ u = -1 := by
  have h2 : Nat.card Fˣ = 2 := by rw [Nat.card_units, hF]
  have hu : u ^ 2 = 1 := by
    have := pow_card_eq_one' (G := Fˣ) (x := u)
    rwa [h2] at this
  have hu' : (u : F) * (u : F) = 1 := by
    have := congrArg (fun x : Fˣ => (x : F)) hu
    simpa [pow_two] using this
  rcases mul_self_eq_one_iff.mp hu' with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [Units.val_neg, Units.val_one]; exact h))

end

section

open scoped MatrixGroups
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem card_units_four (hF : Nat.card F = 4) : Nat.card Fˣ = 3 := by
  rw [Nat.card_units, hF]

theorem eq_one_of_pow_three_eq_one_nine (hF : Nat.card F = 9) {d : F}
    (hd : d ^ 3 = 1) : d = 1 := by
  have : Fintype F := Fintype.ofFinite F
  have h1 := FiniteField.pow_card d
  rw [Fintype.card_eq_nat_card, hF] at h1
  calc d = d ^ 9 := h1.symm
    _ = (d ^ 3) ^ 3 := by ring
    _ = 1 := by rw [hd]; norm_num

theorem eq_one_of_pow_three_eq_one_of_natCard_three (hF : Nat.card F = 3) {d : F}
    (hd : d ^ 3 = 1) : d = 1 := by
  have : Fintype F := Fintype.ofFinite F
  have h1 := FiniteField.pow_card d
  rwa [Fintype.card_eq_nat_card, hF, hd, eq_comm] at h1

theorem mul_self_eq_one (hK : Nat.card F = 3) {a : F} (ha : a ≠ 0) : a * a = 1 := by
  have := Fintype.ofFinite F
  have h := FiniteField.pow_card_sub_one_eq_one a ha
  rw [← Nat.card_eq_fintype_card, hK] at h
  simpa [sq] using h

theorem not_isSquare_neg_one_of_card_three (hF : Nat.card F = 3) : ¬ IsSquare (-1 : F) := by
  have : Fintype F := Fintype.ofFinite F
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hF]
  omega

omit [Finite F] in
theorem odd_card_of_two_ne_zero [Finite F] (h : (2 : F) ≠ 0) : Odd (Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  apply FiniteField.odd_card_of_char_ne_two
  intro h2
  apply h
  have : CharP F 2 := ringChar.of_eq h2
  exact_mod_cast CharP.cast_eq_zero F 2

set_option linter.unusedSectionVars false in
theorem unit_mul_self (h3 : Nat.card F = 3) (u : Fˣ) : u * u = 1 := by
  have h2 : Nat.card Fˣ = 2 := by rw [Nat.card_units, h3]
  have := pow_card_eq_one' (G := Fˣ) (x := u)
  rw [h2] at this
  simpa [sq] using this

end

section

open scoped MatrixGroups
variable {F : Type} [Field F] [Finite F] [CharP F 2]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

theorem five_le_of_uni [Finite K] {p f : ℕ} (hK : Nat.card K = (p ^ f) ^ 2) (hq : p ^ f % 4 = 1) :
    5 ≤ p ^ f := by
  have hne : p ^ f ≠ 1 := by
    intro h1
    rw [h1] at hK
    have : Nat.card K = 1 := by simpa using hK
    exact (not_subsingleton K) (Nat.card_eq_one_iff_unique.1 this).1
  omega

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K]

theorem exists_unit_sq_ne_one_fin (hK : 4 ≤ Nat.card K) : ∃ s : Kˣ, s ^ 2 ≠ 1 := by
  by_contra! h
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (h g)
  have h3 : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem units_sq_eq_one_of_card_three (hK : Nat.card K = 3) (u : Kˣ) : u ^ 2 = 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card Kˣ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  rw [← hcard]
  exact pow_card_eq_one'

end

section

open scoped MatrixGroups Matrix
variable {F : Type} [Field F] [Finite F]

end

section

open scoped Pointwise
variable {k : Type} [Field k] [Finite k] [CharP k 2]

end

section

open scoped TensorProduct MonoidAlgebra
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [CharP F 2] in
theorem exists_units_ne_one_of_four_le (hF : 4 ≤ Nat.card F) : ∃ a : Fˣ, a ≠ 1 := by
  have : Nontrivial Fˣ := (Finite.one_lt_card_iff_nontrivial).mp (by
    rw [Nat.card_units]
    omega)
  exact exists_ne (1 : Fˣ)

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem exists_sq_add_sq_neg_one' [Finite F] (hodd : Odd (Nat.card F)) :
    ∃ α β : F, α ^ 2 + β ^ 2 = -1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hR : Fintype.card F % 2 = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.odd_iff.mp hodd
  have hf : (Polynomial.X ^ 2 : Polynomial F).degree = 2 := by simp
  have hg : (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial F).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hR
  refine ⟨a, b, ?_⟩
  simp at hab
  linear_combination hab

theorem exists_sq_ne_one [Finite F] (h5 : 5 ≤ Nat.card F) : ∃ u : F, u ≠ 0 ∧ u ^ 2 ≠ 1 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have := Fintype.ofFinite F
  classical
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1, -1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · have h := hcon x hx
      have h1 : (x - 1) * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h | h
      · simp [show x = 1 by linear_combination h]
      · simp [show x = -1 by linear_combination h]
  have h3 : Fintype.card F ≤ 3 :=
    calc Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
      _ ≤ ({0, 1, -1} : Finset F).card := Finset.card_le_card hsub
      _ ≤ 3 := Finset.card_le_three
  rw [Nat.card_eq_fintype_card] at h5
  omega

end

section

open scoped commutatorElement
variable {K : Type*} [Field K]

theorem four_pow_four (hK : Nat.card K = 4) (a : K) : a ^ 4 = a := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card a
  rwa [← Nat.card_eq_fintype_card, hK] at h

end

section

open scoped commutatorElement
variable {K : Type*} [Field K] [Finite K]

theorem two_eq_zero_of_natCard_two (h : Nat.card K = 2) : (2 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have h1 := Nat.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, h] at h1
  exact_mod_cast h1

end

section

open scoped commutatorElement
variable {K : Type*} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
theorem pow_four_of_card (hK : Nat.card K = 4) (x : K) : x ^ 4 = x := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hK] at h

omit [CharP K 2] in
theorem pow_three_of_card (hK : Nat.card K = 4) {x : K} (hx : x ≠ 0) : x ^ 3 = 1 := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  rwa [← Nat.card_eq_fintype_card, hK] at h

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem exists_pow_three_eq [Finite K] (h9 : 9 ∣ Nat.card K - 1) {ζ : Kˣ}
    (hζ : ζ ^ 3 = 1) : ∃ ν : Kˣ, ν ^ 3 = ζ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg ζ)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  obtain ⟨m, hm⟩ := h9
  have h1 : ((Nat.card K - 1 : ℕ) : ℤ) ∣ k * 3 := by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, _root_.zpow_mul]
    exact_mod_cast hζ
  rw [hm] at h1
  obtain ⟨t, ht⟩ := h1
  refine ⟨g ^ ((m : ℤ) * t), ?_⟩
  rw [← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  push_cast at ht ⊢
  linarith

theorem exists_twistedE6_sigma_ne {f : ℕ} (hf : 1 ≤ f) [Finite K]
    (hK : Nat.card K = (2 ^ f) ^ 2) {σ : K ≃+* K} (hσ : ∀ c, σ c = c ^ 2 ^ f) :
    ∃ d : K, σ d ≠ d := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, hK] at hζ
  have hq : 2 ≤ 2 ^ f := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hf)
  refine ⟨ζ, fun h => ?_⟩
  rw [hσ] at h
  have h1 : ζ ^ (2 ^ f - 1) = 1 := by
    refine Units.ext ?_
    have e : (ζ : K) ^ (2 ^ f - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, h]
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact mul_right_cancel₀ ζ.ne_zero e
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hζ] at h2
  have h3 := Nat.le_of_dvd (by omega) h2
  have h4 : 2 ^ f < (2 ^ f) ^ 2 := by nlinarith
  omega

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem pow_card_eq [Finite K] {q : ℕ} (hK : Nat.card K = q) (x : K) : x ^ q = x := by
  have : Fintype K := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2] {j : ℕ}

omit [CharP K 2] in
theorem pow_pow_frob_eq (hK : Nat.card K = (2 ^ j) ^ 2) (c : K) : (c ^ 2 ^ j) ^ 2 ^ j = c := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card c
  rw [← Nat.card_eq_fintype_card, hK] at h
  rw [← pow_mul, ← sq]
  exact h

end

section

open scoped commutatorElement
variable {k : Type} [Field k]

end

section

open scoped commutatorElement Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

section

open scoped commutatorElement Pointwise
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem sq_add_self_add_one (hK : Nat.card K = 4) {ω : K} (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ω ^ 2 + ω + 1 = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have h3 : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  have hpow : (Units.mk0 ω h0) ^ 3 = 1 := by rw [← h3]; exact pow_card_eq_one'
  have hpow' : ω ^ 3 = 1 := by
    have := congrArg Units.val hpow
    rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hpow'
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1)

end

section

variable {E : Type*} [Field E]

theorem pow_card_fix [Finite E] (ρ : E →+* E) {x : E} (hx : ρ x = x) :
    x ^ Nat.card {y : E // ρ y = y} = x := by
  let K := ρ.eqLocusField (RingHom.id E)
  have : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card {y : E // ρ y = y} = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => Iff.rfl)
  have h := congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : K))
  rw [hcard]
  simpa using h

end

section

variable {F : Type} [Field F]

theorem t2Bo_exists_sq_ne_one [Finite F] (h5 : 5 ≤ Nat.card F) : ∃ a : Fˣ, (a : F) ^ 2 ≠ 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcard : 5 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  have hlt : ({0, 1, -1} : Finset F).card < (Finset.univ : Finset F).card := by
    calc ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
      _ < Fintype.card F := by omega
      _ = (Finset.univ : Finset F).card := Finset.card_univ.symm
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  refine ⟨Units.mk0 a ha0, fun h => ?_⟩
  have h' : (a - 1) * (a + 1) = 0 := by
    simp only [Units.val_mk0] at h
    linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact ha1 (sub_eq_zero.1 h'')
  · exact ha2 (eq_neg_of_add_eq_zero_left h'')

end

section

variable {F : Type} [Field F] [Finite F]

theorem three_eq_zero_of_card_nine (hF : Nat.card F = 9) : (3 : F) = 0 := by
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hF]
    norm_num
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : CharP F 3 := charP_of_card_eq_prime_pow hcardF
  exact_mod_cast CharP.cast_eq_zero F 3

end

section

variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [CharP F 2] in
theorem exists_omega_eightU (hF : Nat.card F = (2 ^ 1) ^ 2) :
    ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 := by
  classical
  have := Fintype.ofFinite F
  have hF4 : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card, hF]; norm_num
  obtain ⟨ω, hω⟩ : ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have hle : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := (Finset.card_le_card hle).trans (Finset.card_le_two (a := (0 : F)) (b := 1))
    rw [Finset.card_univ, hF4] at this
    omega
  refine ⟨ω, hω.1, hω.2, ?_⟩
  have := FiniteField.pow_card_sub_one_eq_one ω hω.1
  rwa [hF4] at this

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem exists_ne_zero_one_of_card [Finite K] (h : Nat.card K = 4) : ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have h' : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card]; exact h
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [hcon x hx]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, h'] at this
  have h2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  omega

end

section

variable {K : Type} [Field K]

theorem eq_one_of_card_two (hK : Nat.card K = 2) {a : K} (ha : a ≠ 0) : a = 1 := by
  obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' (0 : K)).1 hK
  exact (hc a ha).trans (hc 1 one_ne_zero).symm

theorem sp44_cases [Finite K] (hK : Nat.card K = 4) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (c : K) : c = 0 ∨ c = 1 ∨ c = ω ∨ c = ω ^ 2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have h4 : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have hc4 : c ^ 4 = c := by
    have := FiniteField.pow_card c
    rw [h4] at this
    exact this
  have key : c * (c - 1) * (c - ω) * (c - ω ^ 2) = 0 := by
    linear_combination hc4 + (c ^ 2 - c ^ 3 + (ω - 1) * (c ^ 2 - c)) * hω
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h)))

theorem units_eq_one_of_pow_three [Finite K] (h3 : ¬ 3 ∣ Nat.card K - 1) {c : Kˣ}
    (hc : c ^ 3 = 1) : c = 1 := by
  have hord : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc
  have hdvd : orderOf c ∣ Nat.card K - 1 := by
    rw [← Nat.card_units]
    exact orderOf_dvd_natCard c
  rcases (Nat.dvd_prime Nat.prime_three).1 hord with h | h
  · exact orderOf_eq_one_iff.1 h
  · exact absurd (h ▸ hdvd) h3

end

section

variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem odd_card_units_e8 {n : ℕ} (hn : 1 ≤ n) (hK : Nat.card K = 2 ^ n) : Odd (Nat.card Kˣ) := by
  rw [Nat.card_units, hK]
  exact Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' (by omega)).mpr even_two) odd_one

theorem unit_pow_three_of_card_four (hK : Nat.card K = 4) (a : K) (ha : a ≠ 0) : a ^ 3 = 1 := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one a ha
  rwa [← Nat.card_eq_fintype_card, hK] at h

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
theorem pow_natCard_sub_one_eq_one {s : K} (hs : s ≠ 0) : s ^ (Nat.card K - 1) = 1 := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one s hs

end

section

variable {K : Type} [Field K] [Finite K] {q : ℕ}

theorem pow_sq_card_eq (hK : Nat.card K = q ^ 2) (x : K) : x ^ (q ^ 2) = x := by
  have : Fintype K := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

end

section

universe u

theorem burnside_three_ne_zero_of_card {K : Type} [Field K] [Finite K] {n : ℕ}
    (hcard : Nat.card K = (2 ^ n) ^ 2) : (3 : K) ≠ 0 := by
  intro h
  have : Fintype K := Fintype.ofFinite K
  have h3 : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
  have : CharP K 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr h3
  obtain ⟨m, -, hm⟩ := FiniteField.card K 3
  rw [← Nat.card_eq_fintype_card, hcard] at hm
  have h3d : 3 ∣ (2 ^ n) ^ 2 := by
    rw [hm]
    exact dvd_pow_self 3 m.pos.ne'
  have := Nat.prime_three.dvd_of_dvd_pow (Nat.prime_three.dvd_of_dvd_pow h3d)
  omega

theorem card_field_ne_one (K : Type) [Field K] [Finite K] : Nat.card K ≠ 1 := by
  intro h
  have := Finite.one_lt_card (α := K)
  omega

theorem cenUA_one_le_nf {n : ℕ} {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ n) ^ 2) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  rw [pow_zero, one_pow] at hK
  have h1 := Finite.one_lt_card (α := K)
  omega

theorem exists_ne_zero_sq_ne_one_of_four_le {F : Type*} [Field F] [Finite F] (hF : 4 ≤ Nat.card F) :
    ∃ l : F, l ≠ 0 ∧ l ^ 2 ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have := Fintype.ofFinite F
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1, -1} := by
    intro l _
    by_cases hl : l = 0
    · simp [hl]
    · rcases sq_eq_one_iff.1 (h l hl) with h1 | h1 <;> simp [h1]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h3 : ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
  omega

theorem exists_pow_three_eq_of_not_dvd {K : Type} [Field K] [Finite K]
    (hK3 : ¬ 3 ∣ Nat.card K - 1) (s : Kˣ) : ∃ u : Kˣ, u ^ 3 = s := by
  have hcop : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_units]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hK3))
  exact (powCoprime hcop).surjective s

lemma ggJSo1_exists_ne_zero_ne_one_of_card_ne_two {K : Type} [Field K] [Fintype K]
    (hK : Nat.card K ≠ 2) : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  classical
  have : Nontrivial K := ⟨0, 1, zero_ne_one⟩
  have h1 : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h2 : 2 < Nat.card K := by omega
  have hcard : ({0, 1} : Finset K).card = 2 := by
    rw [Finset.card_pair_eq_two_iff]
    exact zero_ne_one
  have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [hcard, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact h2
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, ?_, ?_⟩
  · intro h
    exact hc (by simp [h])
  · intro h
    exact hc (by simp [h])

theorem kd_exists_cube_root (K : Type) [Field K] [Finite K] (h3 : Nat.card K % 3 = 1) :
    ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have hdvd : 3 ∣ Nat.card Kˣ := by
    rw [Nat.card_units K]
    have : 0 < Nat.card K := Nat.card_pos
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 hdvd
  rw [orderOf_eq_prime_iff] at hg
  refine ⟨(g : K), ?_, fun e => hg.2 (Units.ext e)⟩
  rw [← Units.val_pow_eq_pow_val, hg.1, Units.val_one]

theorem kd_two_ne_zero_of_card (K : Type) [Field K] [Finite K] {q : ℕ}
    (hq : Nat.card K = q ^ 2) (hodd : q % 2 = 1) : (2 : K) ≠ 0 := by
  intro h2
  let := Fintype.ofFinite K
  have hchar : ringChar K = 2 := by
    have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    exact ringChar.eq K 2
  have hev := FiniteField.even_card_of_char_two hchar
  rw [← Nat.card_eq_fintype_card, hq] at hev
  have ho : q ^ 2 % 2 = 1 := Nat.odd_iff.mp (Nat.odd_iff.mpr hodd).pow
  omega

theorem natCast_eq_zero_of_card {F : Type} [Field F] [Finite F] {p : ℕ} (hF : Nat.card F = p) :
    (p : F) = 0 := by
  have := Fintype.ofFinite F
  rw [← hF, Nat.card_eq_fintype_card]
  exact Nat.cast_card_eq_zero F

lemma ndq_char_two {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) : (2 : F) = 0 := by
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by rwa [Nat.card_eq_fintype_card] at hF
  have : CharP F 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2) (by simpa using hcard)
  exact CharP.cast_eq_zero F 2

theorem nonempty_ringEquiv_of_card {F G : Type} [Field F] [Finite F] [Field G] [Finite G]
    (h : Nat.card F = Nat.card G) : Nonempty (F ≃+* G) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  exact ⟨FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h])⟩

lemma one_le_card_field {K : Type} [Field K] [Finite K] : 1 ≤ Nat.card K := by
  have : Nonempty K := ⟨0⟩
  have := Nat.card_pos (α := K)
  omega

lemma qTwoFour_exists_cube_root {F0 : Type} [Field F0] [Finite F0]
    (hF0 : Nat.card F0 = 4) :
    ∃ ω : F0, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ ω ≠ 0 := by
  have hcard : Nat.card F0ˣ = 3 := by
    have h := Nat.card_units F0
    omega
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F0ˣ)
  rw [hcard] at hζ
  refine ⟨(ζ : F0), ?_, ?_, ?_⟩
  · have hζ3 : ζ ^ 3 = 1 := by rw [← hζ]; exact pow_orderOf_eq_one ζ
    rw [← Units.val_pow_eq_pow_val, hζ3, Units.val_one]
  · intro h
    have hζ1 : ζ = 1 := Units.ext h
    rw [hζ1] at hζ
    have : (1 : ℕ) = 3 := by simp at hζ
    omega
  · exact ζ.ne_zero

theorem three_eq_zero_of_card_eq_three {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 3) :
    (3 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rwa [Nat.card_eq_fintype_card] at hK
  let e : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime (R := K) (p := 3) (by norm_num) hcard
  have h3 : (3 : ZMod 3) = 0 := by decide
  calc (3 : K) = e (3 : ZMod 3) := (map_ofNat e 3).symm
    _ = e 0 := by rw [h3]
    _ = 0 := map_zero e

theorem triOdd_exists_ne_zero_sq_ne_one {F : Type} [Field F] (h4 : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have : Finite F := (Nat.card_pos_iff.1 (by omega)).2
  obtain ⟨x, hx⟩ : IsCyclic Fˣ := by infer_instance
  refine ⟨x, Units.ne_zero x, fun h ↦ ?_⟩
  grw [Nat.card_eq_card_units_add_one F, ← orderOf_eq_card_of_forall_mem_zpowers hx,
    orderOf_le_of_pow_eq_one zero_lt_two (Units.ext <| by simpa using h)] at h4
  omega

theorem two_ne_zero_of_card_eq_three {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 3) :
    (2 : K) ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by rwa [Nat.card_eq_fintype_card] at hK
  let e : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime (R := K) (p := 3) (by norm_num) hcard
  intro h2
  have h2' : e (2 : ZMod 3) = e 0 := by
    rw [map_zero, map_ofNat]
    exact h2
  have h : (2 : ZMod 3) = 0 := e.injective h2'
  exact absurd h (by decide)

theorem u4_exists_cube_root {F : Type} [Field F] [Finite F] (h3 : 3 ∣ Nat.card F - 1) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  have hdvdU : 3 ∣ Nat.card Fˣ := by
    rw [Nat.card_units]
    exact h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g3, hg3⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 3 hdvdU
  have hω3 : (g3 : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg3, pow_orderOf_eq_one, Units.val_one]
  have hω1 : (g3 : F) ≠ 1 := by
    intro h1
    have hg1 : g3 = 1 := Units.ext h1
    rw [hg1, orderOf_one] at hg3
    exact absurd hg3 (by norm_num)
  refine ⟨g3, ?_⟩
  have h1 : ((g3 : F) - 1) * ((g3 : F) ^ 2 + (g3 : F) + 1) = 0 := by
    linear_combination hω3
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (sub_eq_zero.mp h2) hω1
  · exact h2

theorem uc22pwI2_card_rootsOfUnity_le {F : Type} [Field F] [Finite F] {p : ℕ} (hp : 0 < p) :
    Nat.card {x : Fˣ // x ^ p = 1} ≤ p := by
  have : Fintype Fˣ := Fintype.ofFinite Fˣ
  have : DecidableEq Fˣ := Classical.decEq Fˣ
  have : IsCyclic Fˣ := instIsCyclicUnitsOfFinite
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hp

theorem uc22s217u38_exists_root {K : Type} [Field K] [Finite K] (hK : Nat.card K = 64) :
    ∃ t : K, t ^ 9 = 1 ∧ t ^ 3 ≠ 1 := by
  have hcard : Nat.card Kˣ = 63 := by simp only [Nat.card_units, hK]
  by_contra hne
  have hall : ∀ x : Kˣ, x ^ 21 = 1 := fun x => by
    have h63 : (x : K) ^ 63 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hcard, pow_card_eq_one', Units.val_one]
    have h9 : ((x : K) ^ 7) ^ 9 = 1 := by rw [← pow_mul]; exact h63
    have h3 : ((x : K) ^ 7) ^ 3 = 1 := by
      by_contra h3
      exact hne ⟨(x : K) ^ 7, h9, h3⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (21 : ℕ) = 7 * 3 from rfl, pow_mul]
    exact h3
  have hexp : Monoid.exponent Kˣ ∣ 21 := Monoid.exponent_dvd_iff_forall_pow_eq_one.2 hall
  rw [IsCyclic.exponent_eq_card, hcard] at hexp
  norm_num at hexp

section

open Matrix
variable {F : Type} [Field F] [Finite F] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP F p]

end

section

open Matrix
variable {K : Type*} [Field K]

omit [Field K] in
theorem omegaTwo_eq_one_of_ne_zero [Field K] (hK : Nat.card K = 2) {x : K}
    (hx : x ≠ 0) : x = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card, hK, sq] at h
  exact mul_left_cancel₀ hx (h.trans (mul_one x).symm)

end

section

open Matrix
variable {K : Type} [Field K]

theorem neg_one_pow_eq [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    (-1 : K) ^ q = -1 := by
  rcases Nat.even_or_odd q with hq | hq
  · have hchar : ringChar K = 2 := by
      have := Fintype.ofFinite K
      rw [FiniteField.even_card_iff_char_two, ← Nat.card_eq_fintype_card, hK]
      exact Nat.even_iff.mp (Nat.even_pow.mpr ⟨hq, by norm_num⟩)
    have h1 : (-1 : K) = 1 := neg_one_eq_one_iff.mpr hchar
    rw [h1, one_pow]
  · exact hq.neg_one_pow

end

section

open Polynomial Matrix
variable {K : Type} [Field K]

theorem three_ne_zero_of_card_eq_two [Finite K] (hK : Nat.card K = 2) : (3 : K) ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 2 := charP_of_card_eq_prime_pow (p := 2) (f := 1)
    (by rw [← Nat.card_eq_fintype_card, hK, pow_one])
  have h3 : (3 : K) = 1 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc (3 : K) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  rw [h3]
  exact one_ne_zero

end

section

open Subgroup
variable {k : Type} [Field k] [Finite k] {f : ℕ}

theorem involutive_of_natCard_eq (hK : Nat.card k = (2 ^ f) ^ 2) {θ : k →+* k}
    (hσ : ∀ c, θ c = c ^ (2 ^ f)) (c : k) : θ (θ c) = c := by
  have : Fintype k := Fintype.ofFinite k
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
theorem tdPowFour (hK : Nat.card K = (2 ^ 1) ^ 2) (x : K) : x ^ 4 = x := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, hK]
    norm_num
  have h := FiniteField.pow_card x
  rwa [hc] at h

end

section

open scoped Pointwise
variable {F : Type} [Field F] [Finite F] {n : ℕ}

theorem two_le_two_pow_of_card (hF : Nat.card F = (2 ^ n) ^ 2) : 2 ≤ 2 ^ n := by
  have : Fintype F := Fintype.ofFinite F
  have hcard : 2 ≤ Nat.card F := by
    have h := Fintype.one_lt_card (α := F)
    rwa [Nat.card_eq_fintype_card]
  have hn : n ≠ 0 := by
    intro hn
    rw [hn] at hF
    have h1 : Nat.card F = 1 := by simpa using hF
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

end

section

open scoped commutatorElement
variable {K : Type*} [Field K]

theorem neg_one_ne_one_of_odd [Finite K] (hq : Odd (Nat.card K)) : (-1 : K) ≠ 1 := by
  intro h
  have := Fintype.ofFinite K
  have h2 := FiniteField.even_card_iff_char_two.1 (neg_one_eq_one_iff.1 h)
  rw [Nat.card_eq_fintype_card] at hq
  exact (Nat.not_even_iff_odd.2 hq) (Nat.even_iff.2 h2)

end

section

variable {K : Type*} [Field K] [Finite K] [CharP K 2]

end

section

variable {K : Type} [Field K]

theorem exists_unitValue_equiv [Finite K] : Nonempty (Kˣ ≃* Multiplicative (ZMod (Nat.card K - 1))) := by
  have he : Kˣ ≃* Multiplicative (ZMod (Nat.card Kˣ)) := (zmodCyclicMulEquiv inferInstance).symm
  rw [Nat.card_units] at he
  exact ⟨he⟩

theorem exists_units_pow_three_ne_one [Finite K] (hK : 8 ≤ Nat.card K) :
    ∃ l : Kˣ, l ^ 3 ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, fun h => ?_⟩
  have h1 := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units] at h1
  have := Nat.le_of_dvd (by norm_num) h1
  omega

end

end

end CFSG

end

namespace CFSG.LieType.SeitzGeneration.SpPlaneThreeF2
variable {K : Type} [Field K]

end CFSG.LieType.SeitzGeneration.SpPlaneThreeF2

namespace CFSG.Quasithin.RonanH46
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem irrH_mem_four (hK : Nat.card K = (2 ^ 1) ^ 2) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (x : K) : x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h4 := tdPowFour hK x
  have hprod : x * (x + 1) * (x ^ 2 + x + 1) = 0 := by
    linear_combination h4 + (x + x ^ 3 + x ^ 2) * h2
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl (by linear_combination h' - h2))
  · have hfac : (x - ω) * (x - (ω + 1)) = 0 := by
      linear_combination h - (ω * x + x + 1) * h2 + hω
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h')))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h')))

end CFSG.Quasithin.RonanH46

namespace CFSG.StandardType
open CFSG
variable {F : Type} [Field F] [Finite F]

public theorem ggQ2s08rN_exists_omega (hF : Nat.card F = 4) :
    ∃ ω : Fˣ, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ≠ ω⁻¹ := by
  have hcard : Nat.card Fˣ = 3 := by rw [Nat.card_units, hF]
  have : Nontrivial Fˣ :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨ω, hω1⟩ := exists_ne (1 : Fˣ)
  refine ⟨ω, hω1, unit_pow_three hF ω, ?_⟩
  intro he
  have h2 : ω ^ 2 = 1 := by
    rw [pow_two]
    calc ω * ω = ω⁻¹ * ω := congrArg (fun x : Fˣ => x * ω) he
      _ = 1 := inv_mul_cancel ω
  have h3 : ω ^ 3 = 1 := unit_pow_three hF ω
  have h1 : ω = 1 := by
    have h := (pow_gcd_eq_one (m := 3) (n := 2)).mpr ⟨h3, h2⟩
    have hg : Nat.gcd 3 2 = 1 := by norm_num
    rwa [hg, pow_one] at h
  exact hω1 h1

end CFSG.StandardType

namespace CFSG.ClassicalInvolution.Q3.Q3MFO
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K]

public theorem sq_eq_one_of_ne_zero (hK : Nat.card K = 3) {x : K} (hx : x ≠ 0) : x ^ 2 = 1 := by
  rcases eq_zero_or_one_or_neg_one hK x with h | h | h
  · exact absurd h hx
  · simp [h]
  · simp [h]

end CFSG.ClassicalInvolution.Q3.Q3MFO

namespace CFSG.ClassicalInvolution.Q3.TA3.TwinFr
open CFSG
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem det_eq_one_of_sq_three [Finite F] (h3 : Nat.card F = 3) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A * A = -1) : A.det = 1 := by
  have e : ∀ i j, (A * A) i j = (-1 : Matrix (Fin 2) (Fin 2) F) i j := fun i j => by rw [hA]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  rw [Matrix.det_fin_two]
  by_cases h : A 0 0 + A 1 1 = 0
  · linear_combination A 0 0 * h - e00
  · exfalso
    have h01 : A 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination e01 : A 0 1 * (A 0 0 + A 1 1) = 0)).resolve_right h
    have h10 : A 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination e10 : A 1 0 * (A 0 0 + A 1 1) = 0)).resolve_right h
    have hne : A 0 0 ≠ 0 := fun h0 => by
      have : (1 : F) = 0 := by linear_combination e00 - A 0 0 * h0 - A 1 0 * h01
      exact one_ne_zero this
    have hsq := mul_self_eq_one h3 hne
    exact one_ne_zero (by
      linear_combination three_eq_zero_of_card h3 - e00 + hsq + A 1 0 * h01 : (1 : F) = 0)

end CFSG.ClassicalInvolution.Q3.TA3.TwinFr

namespace CFSG.StandardType.TraceFrame

public lemma card_two_mul_self {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2) (k : K) : k * k = k := by
  rcases eq_zero_or_one_of_card_two hK k with h | h <;> simp [h]

end CFSG.StandardType.TraceFrame

namespace CFSG.Quasithin.F918X.SLTwist

end CFSG.Quasithin.F918X.SLTwist

namespace CFSG.SeitzReduction.F4Pilot

public theorem eq_one_of_irreducible_two {K : Type} [Field K] [CharP K 2] (hK : Nat.card K = 2)
    {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : b = 1 ∧ c = 1 := by
  have hc : c = 1 := by
    rcases eq_zero_or_eq_one_of_card hK c with h | h
    · exact absurd (by rw [h]; ring) (hirr 0)
    · exact h
  refine ⟨?_, hc⟩
  rcases eq_zero_or_eq_one_of_card hK b with h | h
  · exfalso
    apply hirr 1
    rw [h, hc, one_pow, zero_mul, add_zero, CharTwo.add_self_eq_zero]
  · exact h

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16nt_su_exists_omega {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨ω, h0, h1⟩ := exists_ne_zero_one_of_card_four hK
  have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination StandardType.QTwoFrameTorus.frame_pow_three_eq_one hK h0
  exact ⟨ω, h0, h1, (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
