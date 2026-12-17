module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.Factorial.NatCast`

Lemmas about notions from `Mathlib.Data.Nat.Factorial.NatCast` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem a2l_ringChar_ne_two {F : Type} [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    ringChar F ≠ 2 := by
  rw [Ne, FiniteField.even_card_iff_char_two]
  have := Nat.odd_iff.1 hodd
  omega

theorem add_self_eq_zero_mod (K : Type*) [Field K] [CharP K 2] {X : Type*} [AddCommGroup X]
    [Module K X] (x : X) : x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

theorem add_self_eq_zero_of_charTwo (K : Type*) {V : Type*} [Field K] [CharP K 2] [AddCommGroup V]
    [Module K V] (a : V) : a + a = 0 := by
  rw [← two_smul K a, CharTwo.two_eq_zero, zero_smul]

theorem charP_two_of_card_line {F : Type} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = 2 ^ n) : CharP F 2 := by
  have h2 : ringChar F = 2 := by
    rw [FiniteField.even_card_iff_char_two, hcard]
    simp [Nat.pow_mod, Nat.pos_iff_ne_zero.mp hn]
  rw [← h2]
  exact ringChar.charP F

theorem eq_one_of_pow_eq_one_of_not_dvd {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ Fintype.card F - 1) {x : F} (hx : x ^ p = 1) : x = 1 := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hx
    exact zero_ne_one hx
  let u : Fˣ := Units.mk0 x hx0
  have hu : u ^ p = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0]
    exact hx
  have hdvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hu
  have hcard : orderOf u ∣ Fintype.card Fˣ := by
    have h := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers u)
    rw [Nat.card_zpowers] at h
    rwa [Nat.card_eq_fintype_card] at h
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | hp'
  · have h2 : u = 1 := orderOf_eq_one_iff.1 h1
    exact Units.ext_iff.1 h2
  · exfalso
    rw [hp', Fintype.card_units] at hcard
    exact hpd hcard

theorem exists_sq_eq_of_charTwo {K : Type} [Field K] [Finite K] [CharP K 2] (a : K) :
    ∃ μ : K, μ * μ = a := by
  obtain ⟨μ, hμ⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) a
  exact ⟨μ, hμ.symm⟩

lemma neg_eq_self_mod (K : Type*) [Field K] [CharP K 2]
    {A : Type*} [AddCommGroup A] [Module K A] (x : A) : -x = x := by
  rw [← neg_one_smul K x, CharTwo.neg_eq (1 : K), one_smul]

theorem ringChar_eq_three_of_card_nine {E : Type} [Field E] [Fintype E] (h : Fintype.card E = 9) :
    ringChar E = 3 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card E (ringChar E)
  have hdvd : ringChar E ∣ 9 := by
    rw [← h, hn]
    exact dvd_pow_self _ n.ne_zero
  have h3 : ringChar E ∣ 3 ^ 2 := by norm_num; exact hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3)

theorem vec_add_self (K : Type) [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V]
    (w : V) : w + w = 0 := by
  rw [← two_smul K w, CharTwo.two_eq_zero, zero_smul]

section

open Matrix
variable {F : Type} [Field F]

end

section

open Matrix
variable {F : Type} [Field F] [Finite F] [CharP F 2]

set_option linter.unusedSectionVars false in
theorem exists_sq_eq_unit (v : Fˣ) : ∃ r : Fˣ, r * r = v := by
  obtain ⟨r, hr⟩ := isSquare_of_charTwo' (v : F)
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  exact ⟨Units.mk0 r hr0, Units.ext (by simp [hr])⟩

end

section

open Module Submodule
variable {K : Type*} [Field K]

theorem exists_sq_eq_charTwo [Finite K] [CharP K 2] (a : K) : ∃ s : K, s ^ 2 = a := by
  obtain ⟨s, hs⟩ := isSquare_of_charTwo' a
  exact ⟨s, by rw [hs, pow_two]⟩

end

section

open Polynomial
variable {F : Type} [Field F]

theorem exists_sq_sub_mul_sq [Finite F] (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) (e : F) :
    ∃ q0 q1 : F, q0 ^ 2 - c * q1 ^ 2 = e := by
  classical
  have := Fintype.ofFinite F
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hf : (X ^ 2 : F[X]).degree = 2 := degree_X_pow 2
  have hg : (-(C c) * X ^ 2 - C e : F[X]).degree = 2 := by
    have h1 : (-(C c) * X ^ 2 : F[X]).degree = 2 := by
      rw [← C_neg, degree_C_mul (neg_ne_zero.2 hc)]; exact degree_X_pow 2
    rw [degree_sub_eq_left_of_degree_lt (by rw [h1]; exact lt_of_le_of_lt degree_C_le (by norm_num))]
    exact h1
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨a, b, ?_⟩
  simp at hab
  linear_combination hab

end

section

open Subgroup Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem exists_frob_pow (σ : K ≃+* K) : ∃ j : ℕ, ∀ x : K, σ x = x ^ 2 ^ j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let g : K ≃ₐ[ZMod 2] K := AlgEquiv.ofCommutes (e := σ) fun x =>
    congrArg (fun f : ZMod 2 →+* K => f x)
      (Subsingleton.elim (σ.toRingHom.comp (algebraMap (ZMod 2) K)) (algebraMap (ZMod 2) K))
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod 2) 2 K g
  refine ⟨i, fun x => ?_⟩
  have := hi x
  rw [Nat.card_zmod] at this
  exact this

end

section

open scoped MatrixGroups
variable {F : Type} [Field F] [Finite F]

theorem isSquare_map_mul_inv (hF : ringChar F ≠ 2) (σ : F ≃+* F) {x : F} (hx : x ≠ 0) :
    IsSquare (σ x * x⁻¹) := by
  have : Fintype F := Fintype.ofFinite F
  have hσx : σ x ≠ 0 := (map_ne_zero σ).mpr hx
  rw [FiniteField.isSquare_iff hF (mul_ne_zero hσx (inv_ne_zero hx)), mul_pow, inv_pow,
    ← map_pow]
  rcases FiniteField.pow_dichotomy hF hx with h | h <;> rw [h] <;> simp

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

theorem burnsideB4h_unq_charP [Fintype K] (hK : Fintype.card K = 4) : CharP K 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime_pow (f := 2) (by rw [hK]; norm_num)

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem exists_sq_add_sq [Finite K] (hK : ringChar K ≠ 2) (c : K) :
    ∃ y z : K, y ^ 2 + z ^ 2 = c := by
  have : Fintype K := Fintype.ofFinite K
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := K)
    (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C c)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by norm_num) c) hodd
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C]
    at hab
  exact ⟨a, b, by linear_combination hab⟩

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

theorem exists_mul_self_eq [Finite K] (x : K) : ∃ r : K, r * r = x := by
  obtain ⟨r, hr⟩ := isSquare_of_charTwo' x
  exact ⟨r, hr.symm⟩

end

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
theorem omegaInv_add_self [CharP K 2] (v : V) : v + v = 0 := by
  rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]

end

section

variable {K : Type} [Field K]

theorem eq_of_involution [Finite K] [CharP K 2] {σ σ' : K →+* K}
    (h : ∀ x, σ (σ x) = x) (h' : ∀ x, σ' (σ' x) = x) (hσ : ∃ x, σ x ≠ x)
    (hσ' : ∃ x, σ' x ≠ x) : ∀ x, σ x = σ' x := by
  classical
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hcomm : ∀ (τ : K →+* K) (x : ZMod 2), τ (algebraMap (ZMod 2) K x) =
      algebraMap (ZMod 2) K x := fun τ x => by
    have := congrArg (fun φ : ZMod 2 →+* K => φ x)
      (Subsingleton.elim (τ.comp (algebraMap (ZMod 2) K)) (algebraMap (ZMod 2) K))
    simpa using this
  let toAlg : (τ : K →+* K) → (∀ x, τ (τ x) = x) → K ≃ₐ[ZMod 2] K := fun τ hτ =>
    AlgEquiv.ofCommutes (e := RingEquiv.ofBijective τ ⟨τ.injective, fun y => ⟨τ y, hτ y⟩⟩)
      (hcomm τ)
  have happ : ∀ (τ : K →+* K) (hτ : ∀ x, τ (τ x) = x) (x : K), toAlg τ hτ x = τ x :=
    fun _ _ _ => rfl
  set e := toAlg σ h with he
  set e' := toAlg σ' h' with he'
  have : Fintype (K ≃ₐ[ZMod 2] K) := Fintype.ofFinite _
  have hsq : ∀ (τ : K →+* K) (hτ : ∀ x, τ (τ x) = x), toAlg τ hτ ^ 2 = 1 := fun τ hτ =>
    AlgEquiv.ext fun x => by
      rw [pow_two, AlgEquiv.mul_apply, happ τ hτ, happ τ hτ, hτ, AlgEquiv.one_apply]
  have hne1 : e ≠ 1 := fun h1 => by
    obtain ⟨x, hx⟩ := hσ
    exact hx (by rw [← happ σ h x, ← he, h1]; rfl)
  have hne1' : e' ≠ 1 := fun h1 => by
    obtain ⟨x, hx⟩ := hσ'
    exact hx (by rw [← happ σ' h' x, ← he', h1]; rfl)
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := hne
  have hee : e ≠ e' := fun h2 => hx (by rw [← happ σ h x, ← happ σ' h' x, ← he, ← he', h2])
  have hcard := IsCyclic.card_pow_eq_one_le (α := K ≃ₐ[ZMod 2] K) (n := 2) (by norm_num)
  have hsub : ({1, e, e'} : Finset (K ≃ₐ[ZMod 2] K)) ⊆
      Finset.univ.filter (fun a : K ≃ₐ[ZMod 2] K => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ha with rfl | rfl | rfl
    · exact one_pow 2
    · exact hsq σ h
    · exact hsq σ' h'
  have h3 : ({1, e, e'} : Finset (K ≃ₐ[ZMod 2] K)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hee]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne1.symm, hne1'.symm⟩
  have := Finset.card_le_card hsub
  omega

end

section

variable {K : Type} [Field K] [Finite K]

set_option linter.unusedSectionVars false in
theorem two_ne_zero_of_char3 [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K 3] at this
  omega

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

section

theorem charP_two_of_card_pow_nl2 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (h : Fintype.card F = 2 ^ n) : CharP F 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime_pow h

theorem exists_frobPow_eq {K : Type} [Field K] [Fintype K] [CharP K 2]
    (σ₀ : K ≃+* K) :
    ∃ a : ℕ, ∀ c, σ₀ c = c ^ 2 ^ a := by
  let := ZMod.algebra K 2
  let g : K ≃ₐ[ZMod 2] K := AlgEquiv.ofCommutes (e := σ₀) (fun c => by
    rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast])
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (k := ZMod 2) (l := K) (p := 2) g
  refine ⟨i, fun c => ?_⟩
  have := hi c
  rw [Nat.card_zmod] at this
  exact this

theorem exists_pow_of_card_sq {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) : ∃ f : ℕ, 1 ≤ f ∧ q = ringChar K ^ f ∧ (ringChar K).Prime := by
  have := ringChar.charP K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hq : q ∣ ringChar K ^ (n : ℕ) := by
    rw [← hn, hK]
    exact dvd_pow_self q two_ne_zero
  obtain ⟨f, -, hqf⟩ := (Nat.dvd_prime_pow hp).1 hq
  refine ⟨f, ?_, hqf, hp⟩
  by_contra h0
  have hf0 : f = 0 := by omega
  rw [hf0, pow_zero] at hqf
  have h1 : Fintype.card K = 1 := by rw [hK, hqf]; norm_num
  have := Fintype.one_lt_card (α := K)
  omega

theorem exists_ringEquiv_sq_eq {K : Type} [Field K] [Finite K] [CharP K 2] :
    ∃ ε : K ≃+* K, ∀ c : K, ε c ^ 2 = c :=
  ⟨(frobeniusEquiv K 2).symm, fun c => frobeniusEquiv_symm_pow_p K 2 c⟩

theorem exists_sq_sub_eq_neg_one {F : Type} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) (l : F) (hl : l ≠ 0) :
    ∃ a b : F, a ^ 2 - l * b ^ 2 = -1 := by
  have : Fintype F := Fintype.ofFinite F
  have hdeg : (Polynomial.X ^ 2 : Polynomial F).degree = 2 := by
    rw [Polynomial.degree_X_pow]; rfl
  have hdeg2 :
      (Polynomial.C (-l) * Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial F).degree = 2 := by
    rw [Polynomial.degree_add_C (by
      rw [Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.2 hl)]; norm_num)]
    rw [Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.2 hl)]
    rfl
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := (Polynomial.X ^ 2 : Polynomial F))
    (g := (Polynomial.C (-l) * Polynomial.X ^ 2 + Polynomial.C 1)) hdeg hdeg2
    (FiniteField.odd_card_of_char_ne_two hF2)
  refine ⟨a, b, ?_⟩
  simp at h
  linear_combination h

lemma fepome_trace_quadratic_zero {F K : Type} [Field F] [Finite F] [CharP F 2]
    [Field K] [Finite K] [Algebra F K] (g : K → F) (_hg0 : g 0 = 0)
    (hgadd : ∀ μ ν : K, g (μ + ν) = g μ + g ν)
    (hgsmul : ∀ (c : F) (μ : K), g (c • μ) = c ^ 2 * g μ)
    (lam : K) (hlam : lam ≠ 1) (hinv : ∀ μ : K, g (lam * μ) = g μ) :
    g 1 = 0 := by
  classical
  have hfc : ringChar F = 2 := (ringChar.eq_iff).mpr (inferInstance : CharP F 2)
  let L : K → F := fun μ => Classical.choose (FiniteField.isSquare_of_char_two hfc (g μ))
  have hL : ∀ μ : K, (L μ) ^ 2 = g μ := fun μ => by
    rw [pow_two]
    exact (Classical.choose_spec (FiniteField.isSquare_of_char_two hfc (g μ))).symm
  have hLadd : ∀ μ ν : K, L (μ + ν) = L μ + L ν := by
    intro μ ν
    apply CharTwo.sq_inj.mp
    rw [hL (μ + ν), hgadd μ ν, CharTwo.add_sq, ← hL μ, ← hL ν]
  have hLsmul : ∀ (c : F) (μ : K), L (c • μ) = c * L μ := by
    intro c μ
    apply CharTwo.sq_inj.mp
    rw [hL (c • μ), hgsmul c μ, mul_pow, ← hL μ]
  have hLinv : ∀ μ : K, L (lam * μ) = L μ := by
    intro μ
    apply CharTwo.sq_inj.mp
    rw [hL (lam * μ), hinv μ, ← hL μ]
  let Lm : K →ₗ[F] F :=
    { toFun := L
      map_add' := hLadd
      map_smul' := fun c μ => by simpa using hLsmul c μ }
  have hnd : (Algebra.traceForm F K).Nondegenerate := traceForm_nondegenerate F K
  obtain ⟨κ, hκ⟩ : ∃ κ : K,
      (LinearMap.BilinForm.toDual (Algebra.traceForm F K) hnd) κ = Lm :=
    ⟨(LinearMap.BilinForm.toDual (Algebra.traceForm F K) hnd).symm Lm,
      LinearEquiv.apply_symm_apply _ _⟩
  have hκμ : ∀ μ : K, L μ = Algebra.trace F K (κ * μ) := by
    intro μ
    have h1 : (LinearMap.BilinForm.toDual (Algebra.traceForm F K) hnd) κ μ = Lm μ :=
      LinearMap.ext_iff.mp hκ μ
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] at h1
    exact h1.symm
  have hklam : ∀ μ : K, Algebra.trace F K (κ * (lam * μ)) = Algebra.trace F K (κ * μ) := by
    intro μ
    rw [← hκμ (lam * μ), ← hκμ μ, hLinv μ]
  have hzero : κ * (lam - 1) = 0 := by
    apply hnd.1
    intro μ
    have h1 := hklam μ
    rw [Algebra.traceForm_apply,
      show (κ * (lam - 1)) * μ = κ * (lam * μ) - κ * μ by ring,
      map_sub, h1, sub_self]
  have hk0 : κ = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hlam
  have hL1 : L 1 = 0 := by
    rw [hκμ 1, hk0, zero_mul, map_zero]
  rw [← hL 1, hL1]
  simp

theorem four_le_card_of_charP_two_of_ne_two (E : Type) [Field E] [Fintype E]
    [CharP E 2] (h : Fintype.card E ≠ 2) : 4 ≤ Fintype.card E := by
  obtain ⟨n, -, hn⟩ := FiniteField.card E 2
  have h2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
  rw [hn] at h h2 ⊢
  have hn2 : 2 ≤ (n : ℕ) := by
    by_contra hlt
    have hle : (n : ℕ) ≤ 1 := by omega
    have hp2 : 2 ^ (n : ℕ) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    simp only [pow_one] at hp2
    have hge3 : 3 ≤ 2 ^ (n : ℕ) := by omega
    omega
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) hn2

theorem k328r8f_charP (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 8) : CharP F 2 :=
  charP_of_card_eq_prime_pow (p := 2) (f := 3) (by rw [hF]; norm_num)

theorem k328r8f_hc (F : Type) [Field F] [Fintype F] [DecidableEq F] (b c α : F) [CharP F 2] (hα : α ^ 2 + α = 1 + c / b ^ 2) (hb : b ≠ 0) :
    c = b ^ 2 * (α ^ 2 + α + 1) := by
  have h := hα
  rw [div_eq_mul_inv] at h
  have hm : b ^ 2 * (α ^ 2 + α) = b ^ 2 + c := by
    rw [h]; field_simp [hb]
  rw [mul_add, mul_one, hm]
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (-(b ^ 2)) * h2

theorem k328r8f_ofNat_mod2 (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : F) = ((n % 2 : ℕ) : F) := by
  rw [show (OfNat.ofNat n : F) = ((n : ℕ) : F) from rfl]
  exact (CharP.natCast_eq_natCast (R := F) (p := 2) (a := n) (b := n % 2)).mpr
    (Nat.mod_mod n 2).symm

theorem ringChar_eq_two_of_card_eq_two {E : Type} [Field E] [Fintype E]
    (h2 : Fintype.card E = 2) : ringChar E = 2 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card E (ringChar E)
  have hdvd : ringChar E ∣ 2 := by
    have : ringChar E ∣ ringChar E ^ (n : ℕ) := dvd_pow_self _ n.ne_zero
    rwa [← hn, h2] at this
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd

theorem ringHom_comm {F : Type} [Field F] [Finite F] [CharP F 2] (σ τ : F →+* F)
    (x : F) : σ (τ x) = τ (σ x) := by
  let _inst : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfix : ∀ (ρ : F →+* F) (r : ZMod 2),
      ρ (algebraMap (ZMod 2) F r) = algebraMap (ZMod 2) F r := by
    intro ρ r
    have h01 : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
    rcases h01 r with rfl | rfl <;> simp
  let toGal : (F →+* F) → (F ≃ₐ[ZMod 2] F) := fun ρ =>
    AlgEquiv.ofBijective { ρ with commutes' := hfix ρ }
      ⟨ρ.injective, Finite.surjective_of_injective ρ.injective⟩
  have hc : toGal σ * toGal τ = toGal τ * toGal σ :=
    (IsCyclic.isMulCommutative (α := F ≃ₐ[ZMod 2] F)).is_comm.comm _ _
  exact congrArg (fun φ : F ≃ₐ[ZMod 2] F => φ x) hc

lemma vec_neg_eq (K : Type) [Field K] [CharP K 2] {V : Type} [AddCommGroup V]
    [Module K V] (x : V) : -x = x := by
  have h : (-1 : K) • x = x := by rw [CharTwo.neg_eq (1 : K), one_smul]
  simpa using h

theorem w183_self_add_eq_zero {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    (m : V) : m + m = 0 := by
  rw [← two_smul K m, CharTwo.two_eq_zero, zero_smul]

section

open Matrix
variable {K : Type} [Field K] {Mm : Type} [AddCommGroup Mm] [Module K Mm]

theorem add_self_charTwo [CharP K 2] (m : Mm) : m + m = 0 := by
  rw [← two_smul K m, CharTwo.two_eq_zero, zero_smul]

end

section

open Matrix LinearMap
variable {k : Type*} [Field k] [Finite k]

theorem finite_odd_field_two_squares (hk : ringChar k ≠ 2) (μ : k) :
    ∃ b s : k, b ^ 2 + s ^ 2 = μ := by
  classical
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  by_cases h : IsSquare (-1 : k)
  · obtain ⟨i, hi⟩ := h
    refine ⟨(μ + 1) / 2, i * (μ - 1) / 2, ?_⟩
    have hi2 : i ^ 2 = -1 := by rw [pow_two]; exact hi.symm
    field_simp
    ring_nf
    rw [hi2]
    ring
  · let hfact : Fact (∀ r : k, r ^ 2 ≠ (-1 : k) + 0 * r) := ⟨by
      intro r hr
      apply h
      refine ⟨r, ?_⟩
      have hr' : r * r = -1 := by
        rw [← pow_two]
        simpa using hr
      exact hr'.symm⟩
    let hfield : Field (QuadraticAlgebra k (-1 : k) 0) :=
      @QuadraticAlgebra.instField k _ (-1) 0 hfact
    let hfin : Finite (QuadraticAlgebra k (-1 : k) 0) :=
      Module.finite_of_finite k
    obtain ⟨y, hy⟩ := @FiniteField.norm_surjective k (QuadraticAlgebra k (-1 : k) 0)
      (inferInstance : Field k) hfield
      (inferInstance : Algebra k (QuadraticAlgebra k (-1 : k) 0)) hfin μ
    refine ⟨y.re, y.im, ?_⟩
    rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def] at hy
    simpa [pow_two] using hy

end

section

open Module
variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] [FiniteDimensional F V] in
theorem NM_two_smul_zero (x : V) : (2 : F) • x = 0 := by
  rw [CharTwo.two_eq_zero, zero_smul]

end

section

open Module
variable {K : Type*} [Field K] {N : Type*} [AddCommGroup N] [Module K N] [CharP K 2]

theorem two_smul_eq_zero_charTwo (x : N) : (2 : K) • x = 0 := by
  rw [CharTwo.two_eq_zero, zero_smul]

end

section

open Module
variable {K : Type*} {R : Type*} [Field K] [CharP K 2] [Ring R] [Algebra K R]

variable (K) in
include K in
theorem add_self_eq_zero_alg (x : R) : x + x = 0 := by
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2
    simpa using this
  rw [← two_smul K x, h2, zero_smul]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

theorem exists_frobenius_equiv [Finite K] [CharP K 2] : ∃ Fr : K ≃+* K, ∀ x, Fr x = x ^ 2 := by
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  exact ⟨frobeniusEquiv K 2, fun x => rfl⟩

end

section

open scoped commutatorElement
open Module
variable {K : Type*} {V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

end

section

open scoped commutatorElement
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem rckSOmM1_neg_eq_self [CharP K 2] (x : V) : -x = x := by
  rw [← neg_one_smul K x, CharTwo.neg_eq, one_smul]

end

section

variable {F : Type} {M : Type} [Field F] [AddCommGroup M] [Module F M] [CharP F 2]

include F in
theorem neg_vec (x : M) : -x = x := by
  rw [← neg_one_smul F x, CharTwo.neg_eq, one_smul]

end

section

variable {K : Type} [Field K] [Finite K]

set_option linter.unusedSectionVars false in
theorem two_ne_zero_of_ringChar (hodd : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hp, -⟩ := FiniteField.card K (ringChar K)
  have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  have hdvd : ringChar K ∣ 2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).1 h2
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact hodd h1

end

section

variable {k : Type*} [Field k]

end

end

end CFSG

end

namespace CFSG.StandardType.RCKC1
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

public theorem rckSOmM1_sub_eq_add [CharP K 2] (a b : V) : a - b = a + b := by
  rw [sub_eq_add_neg, rckSOmM1_neg_eq_self (K := K)]

end CFSG.StandardType.RCKC1

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328r7p_aniso (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 8) :
    ∀ x y : F, x ^ 2 + 1 * x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  have : CharP F 2 := k328r8f_charP F hF
  intro x y h
  by_cases hy : y = 0
  · subst hy
    have hx2 : x ^ 2 = 0 := by linear_combination h
    exact ⟨sq_eq_zero_iff.mp hx2, rfl⟩
  · exfalso
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    set t := x * y⁻¹ with ht
    have hx_eq : x = t * y := by rw [ht, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hxy : t ^ 2 + t + 1 = 0 := by
      have hmul : y ^ 2 * (t ^ 2 + t + 1) = 0 := by
        rw [← h, hx_eq]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hy2
    have ht3 : t ^ 3 = 1 := by
      have h0 : (t + 1) * (t ^ 2 + t + 1) = 0 := by rw [hxy, mul_zero]
      have h1 : t ^ 3 + 1 = 0 := by
        linear_combination h0 - (t ^ 2 + t) * CharTwo.two_eq_zero (R := F)
      have h2 : t ^ 3 = -1 := eq_neg_of_add_eq_zero_left h1
      rwa [CharTwo.neg_eq] at h2
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0] at h
      simp at h
      exact hy h
    have htne : t ≠ 0 := by rw [ht]; exact mul_ne_zero hx (inv_ne_zero hy)
    have ht7 : t ^ 7 = 1 := by
      have hq := FiniteField.pow_card_sub_one_eq_one (K := F) t htne
      have hcard : Fintype.card F - 1 = 7 := by rw [hF]
      rwa [hcard] at hq
    have h1 : orderOf t ∣ 1 := by
      have := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr ht3) (orderOf_dvd_iff_pow_eq_one.mpr ht7)
      simpa using this
    have ht1 : t = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    rw [ht1] at hxy
    exact one_ne_zero (by linear_combination hxy - CharTwo.two_eq_zero (R := F))

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
