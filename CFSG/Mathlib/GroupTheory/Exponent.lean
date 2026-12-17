module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Exponent`

Lemmas about notions from `Mathlib.GroupTheory.Exponent` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem exists_conj_mem_of_sylow {M : Type*} [Group M] [Finite M] {P Q : Subgroup M}
    (hQP : Q ≤ P) {p : ℕ} [hp : Fact p.Prime]
    (hQ : Nat.card Q = p ^ (Nat.card P).factorization p) {a : M} (ha : a ∈ P)
    (hap : orderOf a = p) : ∃ g ∈ P, g⁻¹ * a * g ∈ Q := by
  have hQ' : Nat.card (Q.subgroupOf P) = p ^ (Nat.card P).factorization p := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hQP).toEquiv, hQ]
  let S₀ : Sylow p P := Sylow.ofCard (Q.subgroupOf P) hQ'
  have hS₀ : (S₀ : Subgroup P) = Q.subgroupOf P := Sylow.coe_ofCard _ _
  have hpgrp : IsPGroup p (zpowers (⟨a, ha⟩ : P)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hap, pow_one])
  obtain ⟨S, hS⟩ := hpgrp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P S₀ S
  have haS : (⟨a, ha⟩ : P) ∈ (S : Subgroup P) := hS (Subgroup.mem_zpowers _)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at haS
  rw [hS₀, Subgroup.mem_subgroupOf] at haS
  refine ⟨(g : M), g.2, ?_⟩
  simpa [MulAut.smul_def, ← map_inv, MulAut.conj_apply, mul_assoc] using haS

open scoped Pointwise in
theorem exists_conj_pow_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hcard : (Nat.card G).factorization p = 1) {x y : G} (hx : orderOf x = p)
    (hy : orderOf y = p) : ∃ g : G, ∃ k : ℕ, y = g * x ^ k * g⁻¹ := by
  have hpx : Nat.card (Subgroup.zpowers x) = p ^ (Nat.card G).factorization p := by
    rw [Nat.card_zpowers, hx, hcard, pow_one]
  have hpy : Nat.card (Subgroup.zpowers y) = p ^ (Nat.card G).factorization p := by
    rw [Nat.card_zpowers, hy, hcard, pow_one]
  let P : Sylow p G := Sylow.ofCard (Subgroup.zpowers x) hpx
  let Q : Sylow p G := Sylow.ofCard (Subgroup.zpowers y) hpy
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hQ : (Q : Subgroup G) = MulAut.conj g • Subgroup.zpowers x := by
    rw [← hg, Sylow.coe_subgroup_smul, Sylow.coe_ofCard]
  have hyQ : y ∈ (Q : Subgroup G) := by
    rw [Sylow.coe_ofCard]
    exact Subgroup.mem_zpowers y
  rw [hQ] at hyQ
  obtain ⟨t, ht, hty⟩ := (Subgroup.mem_smul_pointwise_iff_exists y (MulAut.conj g) _).1 hyQ
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨g, (n % (p : ℤ)).toNat, ?_⟩
  have hn : x ^ n = x ^ ((n % (p : ℤ)).toNat) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne'), ← hx, zpow_mod_orderOf]
  rw [← hn, ← hty]
  simp [MulAut.smul_def, MulAut.conj_apply]

theorem exists_orderOf_two_part (C : Type*) [Group C] [Finite C] [IsCyclic C] :
    ∃ x : C, orderOf x = 2 ^ (Nat.card C).factorization 2 := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have hd : 2 ^ (Nat.card C).factorization 2 ∣ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.ordProj_dvd _ _
  have h := IsCyclic.card_orderOf_eq_totient hd
  have hpos : 0 <
      (Finset.univ.filter fun a : C => orderOf a = 2 ^ (Nat.card C).factorization 2).card := by
    rw [h]
    exact Nat.totient_pos.mpr (by positivity)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

open scoped Pointwise in
open Equiv in
theorem factorization_card_perm_seven : (Nat.card (Perm (Fin 7))).factorization 2 = 4 := by
  rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 7 = 2 ^ 4 * 315 by decide,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ (315 : ℕ))]

open Equiv in
theorem factorization_seven : (Nat.card (Perm (Fin 7))).factorization 3 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [show (7 : ℕ).factorial = 3 ^ 2 * 560 by decide]
  rw [Nat.factorization_mul (by positivity) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_three]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 560 by norm_num)]

theorem odd_orderOf_pow_two_part {X : Type*} [Group X] [Finite X] (x : X) :
    Odd (orderOf (x ^ 2 ^ (orderOf x).factorization 2)) := by
  set a := (orderOf x).factorization 2 with ha
  have hdvd : 2 ^ a ∣ orderOf x := Nat.ordProj_dvd _ _
  rw [orderOf_pow_of_dvd (by positivity) hdvd]
  have hpos : 0 < orderOf x := orderOf_pos x
  have : ¬ 2 ∣ orderOf x / 2 ^ a := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
  exact Nat.odd_iff.mpr (by omega)

section

open Subgroup
variable {M : Type*} [Group M]

theorem exists_conj_mem_of_le [Finite M] {R S : Subgroup M} (hSR : S ≤ R)
    (hS : Nat.card S = 2 ^ (Nat.card R).factorization 2) {t : M} (ht : t ∈ R)
    (ht2 : orderOf t = 2) : ∃ x ∈ R, x⁻¹ * t * x ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S' : Sylow 2 R := Sylow.ofCard (S.subgroupOf R) (by
    rw [← hS]
    exact Nat.card_congr (subgroupOfEquivOfLe hSR).toEquiv)
  have htR2 : IsPGroup 2 (zpowers (⟨t, ht⟩ : R)) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, ht2, pow_one]
  obtain ⟨T, hT⟩ := htR2.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq R S' T
  refine ⟨x, x.2, ?_⟩
  have htT : (⟨t, ht⟩ : R) ∈ (T : Subgroup R) := hT (mem_zpowers _)
  rw [← hx, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at htT
  obtain ⟨s, hs, hst⟩ := htT
  have hsS : (s : M) ∈ S := by
    have : s ∈ S.subgroupOf R := by
      rwa [show ((S' : Subgroup R)) = S.subgroupOf R from Sylow.coe_ofCard _ _] at hs
    exact mem_subgroupOf.mp this
  have e : x⁻¹ * ⟨t, ht⟩ * x = s := by
    rw [← hst, MulAut.smul_def, MulAut.conj_apply]
    group
  have e' := congrArg Subtype.val e
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e'
  rw [e']
  exact hsS

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X] {p : ℕ}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem factorization_natCard_of_not_dvd_index {T : Subgroup X} (h : ¬ p ∣ T.index) :
    (Nat.card T).factorization p = (Nat.card X).factorization p := by
  have h1 : Nat.card T * T.index = Nat.card X := Subgroup.card_mul_index T
  rw [← h1, Nat.factorization_mul Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite,
    add_apply, Nat.factorization_eq_zero_of_not_dvd h, add_zero]

end

section

open scoped Pointwise
variable {K : Type*} [Group K] [Finite K]

theorem exists_conj_mem {p : ℕ} [Fact p.Prime] (P : Subgroup K)
    (hP : Nat.card P = p ^ (Nat.card K).factorization p) {x : K} {k : ℕ} (hx : orderOf x = p ^ k) :
    ∃ g : K, g * x * g⁻¹ ∈ P := by
  have hX : IsPGroup p (Subgroup.zpowers x) := IsPGroup.of_card (by rw [Nat.card_zpowers, hx])
  obtain ⟨Q, hQ⟩ := hX.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q (Sylow.ofCard P hP)
  refine ⟨g, ?_⟩
  have hxQ : x ∈ (Q : Subgroup K) := hQ (Subgroup.mem_zpowers x)
  have h1 : MulAut.conj g • x ∈ MulAut.conj g • (Q : Subgroup K) :=
    Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) _ hxQ
  rw [← Sylow.coe_subgroup_smul, hg, Sylow.coe_ofCard] at h1
  exact h1

end

section

universe u

theorem exists_orderOf_eq_three_pow {K : Type} [Field K] [Finite K] :
    ∃ l : Kˣ, orderOf l = 3 ^ (Nat.card K - 1).factorization 3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hog : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  refine ⟨g ^ (orderOf g / 3 ^ (Nat.card K - 1).factorization 3), ?_⟩
  have hK : 1 < Nat.card K := Finite.one_lt_card
  refine orderOf_pow_orderOf_div (by rw [hog]; omega) ?_
  rw [hog]
  exact Nat.ordProj_dvd _ _

theorem exponent_eq_three {P : Type} [Group P] (hexp : ∀ g : P, g ^ 3 = 1)
    (hnt : Nat.card P ≠ 1) : Monoid.exponent P = 3 := by
  have hdvd : Monoid.exponent P ∣ 3 := Monoid.exponent_dvd_of_forall_pow_eq_one hexp
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
  · exfalso
    apply hnt
    have h1 : ∀ g : P, g = 1 := fun g => by
      have := Monoid.pow_exponent_eq_one g
      rwa [h, pow_one] at this
    have : Subsingleton P := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
    exact Nat.card_of_subsingleton (1 : P)
  · exact h

open scoped Pointwise in
theorem ld_sylow_conj {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (A B : Subgroup G) (hA : Nat.card A = p ^ (Nat.card G).factorization p)
    (hB : Nat.card B = p ^ (Nat.card G).factorization p) :
    ∃ w : G, ∀ x : G, x ∈ A ↔ w * x * w⁻¹ ∈ B := by
  obtain ⟨w, hw⟩ := MulAction.exists_smul_eq G (Sylow.ofCard A hA) (Sylow.ofCard B hB)
  refine ⟨w, fun x => ?_⟩
  have h2 : MulAut.conj w • A = B := congrArg (fun S : Sylow p G => (S : Subgroup G)) hw
  rw [← h2]
  have := (Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj w) (S := A) (x := x)).symm
  simpa [MulAut.smul_def, MulAut.conj_apply] using this

section

open Subgroup
variable {G : Type u} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem exponent_subgroupOf_eq {X Y : Subgroup G} (h : Y ≤ X) :
    Monoid.exponent ↥(Y.subgroupOf X) = Monoid.exponent ↥Y :=
  Monoid.exponent_eq_of_mulEquiv (subgroupOfEquivOfLe h)

end

section

open Subgroup
variable {G : Type u} [Group G] {r : ℕ}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem exists_le_natCard_eq_pow_factorization [Finite G] (hr : r.Prime) (J : Subgroup G) :
    ∃ R : Subgroup G, R ≤ J ∧ Nat.card ↥R = r ^ (Nat.card ↥J).factorization r := by
  have := Fact.mk hr
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥J) r (Nat.ordProj_dvd _ _)
  exact ⟨K.map J.subtype, Subgroup.map_subtype_le K, by rw [Subgroup.card_subtype, hK]⟩

end

section

open Subgroup
variable {X : Type*} [Group X]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem exponent_subgroupOf {A L : Subgroup X} (h : A ≤ L) :
    Monoid.exponent ↥(A.subgroupOf L) = Monoid.exponent ↥A :=
  Monoid.exponent_eq_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h)

end

section

variable {G : Type*} [Group G] [Finite G]

theorem card_eq_pow_factorization_of_le {p : ℕ} (hp : p.Prime) {P U V : Subgroup G}
    (hPU : P ≤ U) (hUV : U ≤ V) (hP : Nat.card P = p ^ (Nat.card V).factorization p) :
    Nat.card P = p ^ (Nat.card U).factorization p := by
  have h1 : (Nat.card U).factorization p ≤ (Nat.card V).factorization p :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2
      (Subgroup.card_dvd_of_le hUV) p
  have h2 : (Nat.card V).factorization p ≤ (Nat.card U).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization Nat.card_pos.ne', ← hP]
    exact Subgroup.card_dvd_of_le hPU
  rw [hP, le_antisymm h1 h2]

end

section

variable {Q : Type u} [Group Q] [Finite Q]

theorem factorization_two_card_of_odd_index {L : Subgroup Q} (hodd : Odd L.index) :
    (Nat.card L).factorization 2 = (Nat.card Q).factorization 2 := by
  rw [← L.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite,
    add_apply, Nat.factorization_eq_zero_of_not_dvd
      (fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)), add_zero]

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius

public theorem ld_sylow_conj' {J : Type*} [Group J] [Finite J] {p : ℕ} [Fact p.Prime]
    (W A B : Subgroup J) (hAW : A ≤ W) (hBW : B ≤ W)
    (hA : Nat.card A = p ^ (Nat.card W).factorization p)
    (hB : Nat.card B = p ^ (Nat.card W).factorization p) :
    ∃ w ∈ W, ∀ x : J, x ∈ A ↔ w * x * w⁻¹ ∈ B := by
  have hA' : Nat.card (A.subgroupOf W) = p ^ (Nat.card W).factorization p := by
    rw [← hA]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAW).toEquiv
  have hB' : Nat.card (B.subgroupOf W) = p ^ (Nat.card W).factorization p := by
    rw [← hB]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBW).toEquiv
  obtain ⟨w, hw⟩ := ld_sylow_conj (A.subgroupOf W) (B.subgroupOf W) hA' hB'
  refine ⟨w, w.2, fun x => ?_⟩
  by_cases hx : x ∈ W
  · have := hw ⟨x, hx⟩
    simpa [Subgroup.mem_subgroupOf] using this
  · refine ⟨fun h => absurd (hAW h) hx, fun h => absurd ?_ hx⟩
    have h' := hBW h
    have := W.mul_mem (W.mul_mem (W.inv_mem w.2) h') w.2
    simpa [mul_assoc] using this

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius

public theorem ld_lift {J P : Type*} [Group J] [Finite J] [Group P] {p : ℕ} [Fact p.Prime]
    (π : J →* P) (hπ : Function.Surjective π) (U₀ : Subgroup P)
    (hcomm : ∀ u ∈ U₀, ∀ v ∈ U₀, u * v = v * u)
    (U : Subgroup J) (hUW : U ≤ U₀.comap π)
    (hUcard : Nat.card U = p ^ (Nat.card (U₀.comap π)).factorization p)
    (g₀ : P) (hg₀ : g₀ ∈ Subgroup.normalizer (U₀ : Set P)) :
    ∃ g : J, g ∈ Subgroup.normalizer (U : Set J) ∧
      ∀ u ∈ U, π (g * u * g⁻¹) = g₀ * π u * g₀⁻¹ := by
  obtain ⟨t, ht⟩ := hπ g₀
  let V : Subgroup J := U.map (MulAut.conj t).toMonoidHom
  have hV : ∀ y, y ∈ V ↔ t⁻¹ * y * t ∈ U := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hx
    · intro hy
      exact ⟨t⁻¹ * y * t, hy, by simp [MulAut.conj_apply, mul_assoc]⟩
  have hVcard : Nat.card V = Nat.card U :=
    Subgroup.card_map_of_injective (MulAut.conj t).injective
  have hVW : V ≤ U₀.comap π := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : π x ∈ U₀ := hUW hx
    have h2 := (Subgroup.mem_set_normalizer_iff.1 hg₀ (π x)).1 h1
    rw [Subgroup.mem_comap]
    simpa [MulAut.conj_apply, ht] using h2
  obtain ⟨w, hwW, hw⟩ := ld_sylow_conj' (U₀.comap π) V U hVW hUW (hVcard.trans hUcard) hUcard
  refine ⟨w * t, ?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro h
    have e1 := hw (t * h * t⁻¹)
    have e2 := hV (t * h * t⁻¹)
    have e3 : t⁻¹ * (t * h * t⁻¹) * t = h := by group
    rw [e3] at e2
    have e4 : w * t * h * (w * t)⁻¹ = w * (t * h * t⁻¹) * w⁻¹ := by group
    rw [e4, ← e1, e2]
  · intro u hu
    have hπu : π u ∈ U₀ := hUW hu
    have hw' : π w ∈ U₀ := hwW
    have hc : g₀ * π u * g₀⁻¹ ∈ U₀ := (Subgroup.mem_set_normalizer_iff.1 hg₀ (π u)).1 hπu
    have hcw := hcomm _ hw' _ hc
    calc π (w * t * u * (w * t)⁻¹) = π w * (g₀ * π u * g₀⁻¹) * (π w)⁻¹ := by
          simp [mul_assoc, ht]
      _ = g₀ * π u * g₀⁻¹ := by rw [hcw]; group

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
