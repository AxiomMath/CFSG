module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.GroupTheory.Transfer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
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
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Sylow`

Lemmas about notions from `Mathlib.GroupTheory.Sylow` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem card_le_card_sylow {H : Type*} [Group H] [Finite H] {T : Subgroup H}
    (hT : IsPGroup 2 ↥T) (P : Sylow 2 H) : Nat.card T ≤ Nat.card P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := hT.exists_le_sylow
  have h1 : Nat.card T ≤ Nat.card Q := Subgroup.card_le_of_le hQ
  have h2 : Nat.card Q = Nat.card P := by
    rw [Sylow.card_eq_multiplicity Q, Sylow.card_eq_multiplicity P]
  exact h1.trans h2.le

theorem card_sylow_eq {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (S : Sylow p G) {a m : ℕ} (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card S = p ^ a := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  rw [Sylow.card_eq_multiplicity, hG,
    Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm0, add_apply,
    Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem card_sylow_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hpG : p ∣ Nat.card G) (hp2 : ¬ p ^ 2 ∣ Nat.card G) : Nat.card P = p := by
  have hPmult := P.card_eq_multiplicity
  have hPdvd : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  have hpP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hpG
  rcases hPmult' : (Nat.card G).factorization p with _ | _ | e
  · rw [hPmult', pow_zero] at hPmult
    rw [hPmult] at hpP
    exact absurd (Nat.le_of_dvd one_pos hpP) (by have := hp.out.two_le; omega)
  · rw [hPmult', pow_one] at hPmult
    exact hPmult
  · exfalso
    rw [hPmult'] at hPmult
    apply hp2
    refine (pow_dvd_pow p (by omega : 2 ≤ e + 1 + 1)).trans ?_
    rw [← hPmult]
    exact hPdvd

theorem card_sylow_two_of_card {G : Type} [Group G] [Finite G] {a N : ℕ} (hN : Odd N)
    (hG : Nat.card G = 2 ^ a * N) (P : Sylow 2 G) : Nat.card P = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hlow : 2 ^ a ∣ Nat.card P :=
    P.pow_dvd_card_of_pow_dvd_card (by rw [hG]; exact Dvd.intro N rfl)
  have hup : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  rw [hn] at hlow hup ⊢
  have h1 : a ≤ n := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hlow
  have h2 : n ≤ a := by
    by_contra hlt
    push Not at hlt
    have hdvd : 2 ^ a * 2 ∣ 2 ^ a * N := by
      rw [← hG, ← pow_succ]
      exact (pow_dvd_pow 2 hlt).trans hup
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd
    obtain ⟨c, hc⟩ := hN
    omega
  rw [le_antisymm h2 h1]

theorem card_sylow_two_of_card_sixty {H : Type*} [Group H] [Finite H] (hH : Nat.card H = 60)
    (P : Sylow 2 H) : Nat.card P = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 P.isPGroup
  have h1 := (P : Subgroup H).index_mul_card
  rw [hH, hk] at h1
  have h2 := P.not_dvd_index
  have hk6 : k < 6 := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
    have hpos : 0 < (P : Subgroup H).index := Nat.pos_of_ne_zero
      (fun h => by rw [h, zero_mul] at h1; norm_num at h1)
    nlinarith
  rw [hk]
  interval_cases k <;> omega

theorem coe_mulAut_smul_sylow {G : Type*} [Group G] {p : ℕ} (α : MulAut G) (P : Sylow p G) :
    ((α • P : Sylow p G) : Subgroup G) = (P : Subgroup G).map α.toMonoidHom := by
  ext x
  rw [Sylow.pointwise_smul_def, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  rfl

theorem coe_sylow_smul_eq_map {K : Type} [Group K] {p : ℕ} (T : Sylow p K) (g : K) :
    ((g • T : Sylow p K) : Subgroup K) = (T : Subgroup K).map (MulAut.conj g).toMonoidHom := by
  rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
  rfl

theorem cor2Beta_b4_mem_smul {A : Type} [Group A] (T : Sylow 2 A) (g y : A) :
    y ∈ ((g • T : Sylow 2 A) : Subgroup A) ↔ g⁻¹ * y * g ∈ (T : Subgroup A) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

open scoped IsMulCommutative in
theorem eq_one_of_mem_sylow_of_commute_normalizer {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a) {p : ℕ} [Fact p.Prime] (S : Sylow p G)
    [IsMulCommutative (S : Subgroup G)] {z : G} (hzS : z ∈ S)
    (hz : ∀ n ∈ Subgroup.normalizer ((S : Subgroup G) : Set G), n * z = z * n) : z = 1 := by
  classical
  let φ : G →* S := MonoidHom.transfer (MonoidHom.id S)
  have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * z ^ k * g₀ ∈ (S : Subgroup G) →
      g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ hk
    obtain ⟨n, hn, heq⟩ := Sylow.conj_eq_normalizer_conj_of_mem S (z ^ k) g₀
      (S.toSubgroup.pow_mem hzS k) hk
    rw [heq]
    have hc : Commute n (z ^ k) := Commute.pow_right (hz n hn) k
    rw [mul_assoc, ← hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hφz : φ z = ⟨z ^ (S : Subgroup G).index, _⟩ :=
    MonoidHom.transfer_eq_pow (MonoidHom.id S) z key
  have hker : φ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnonab
      apply hab
      apply (MonoidHom.ker_eq_bot_iff φ).mp h
      rw [map_mul, map_mul, mul_comm]
    · exact h
  have h1 : z ^ (S : Subgroup G).index = 1 := by
    have h : φ z = 1 := (MonoidHom.mem_ker).mp (hker ▸ Subgroup.mem_top z)
    rw [hφz] at h
    exact congrArg Subtype.val h
  have h2 : orderOf z ∣ Nat.card (S : Subgroup G) := Subgroup.orderOf_dvd_natCard _ hzS
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.coprime_dvd_left h2 S.card_coprime_index) (orderOf_dvd_of_pow_eq_one h1))

theorem eq_top_of_forall_prime_sylow_le {M : Type*} [Group M] [Finite M] (H : Subgroup M)
    (h : ∀ q : ℕ, q.Prime → ∃ S : Sylow q M, (S : Subgroup M) ≤ H) : H = ⊤ := by
  classical
  have hcardM : Nat.card M ≠ 0 := Nat.card_pos.ne'
  have hcardH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hdvd : Nat.card M ∣ Nat.card H := by
    rw [← Nat.factorization_le_iff_dvd hcardM hcardH]
    intro q
    by_cases hq : q.Prime
    · have : Fact q.Prime := ⟨hq⟩
      obtain ⟨S, hS⟩ := h q hq
      have h1 : Nat.card S ∣ Nat.card H := Subgroup.card_dvd_of_le hS
      rw [Sylow.card_eq_multiplicity] at h1
      exact (hq.pow_dvd_iff_le_factorization hcardH).1 h1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  exact Subgroup.eq_top_of_card_eq H (le_antisymm (Subgroup.card_le_card_group H)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hcardH) hdvd))

theorem exists_conj_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (T : Sylow p G) {P : Subgroup G} (hP : IsPGroup p P) :
    ∃ x : G, ∀ g ∈ P, x * g * x⁻¹ ∈ (T : Subgroup G) := by
  obtain ⟨S, hS⟩ := hP.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G S T
  refine ⟨x, fun g hg => ?_⟩
  rw [← hx, Sylow.coe_subgroup_smul]
  have := Subgroup.smul_mem_pointwise_smul g (MulAut.conj x) (S : Subgroup G) (hS hg)
  rwa [MulAut.smul_def, MulAut.conj_apply] at this

theorem exists_conj_le_of_le {G : Type} [Group G] [Finite G] (S : Sylow 2 G)
    {X D : Subgroup G} (hSX : (S : Subgroup G) ≤ X) (hDX : D ≤ X) (hD : IsPGroup 2 D) :
    ∃ k ∈ X, ∀ d ∈ D, k * d * k⁻¹ ∈ (S : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (D.subgroupOf X) := hD.of_equiv (Subgroup.subgroupOfEquivOfLe hDX).symm
  obtain ⟨R, hR⟩ := hp.exists_le_sylow
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq X R (S.subtype hSX)
  refine ⟨k, k.2, fun d hd => ?_⟩
  have h1 : (⟨d, hDX hd⟩ : X) ∈ (R : Subgroup X) := hR (Subgroup.mem_subgroupOf.mpr hd)
  have h2 : (k : X) * ⟨d, hDX hd⟩ * k⁻¹ ∈ ((S.subtype hSX : Sylow 2 X) : Subgroup X) := by
    rw [← hk, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ h1
  rw [Sylow.coe_subtype, Subgroup.mem_subgroupOf] at h2
  simpa using h2

theorem exists_conj_le_sylow {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {E : Subgroup X} (hE : IsPGroup p E) (U : Sylow p X) :
    ∃ g : X, E.map (MulAut.conj g).toMonoidHom ≤ (U : Subgroup X) := by
  obtain ⟨P, hP⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P U
  refine ⟨g, ?_⟩
  have h : ((g • P : Sylow p X) : Subgroup X) =
      (P : Subgroup X).map (MulAut.conj g).toMonoidHom := by
    ext x
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
    rfl
  rw [← hg, h]
  exact Subgroup.map_mono hP

theorem exists_conj_le_sylow_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (Q : Sylow p G) (E : Subgroup G) (hE : IsPGroup p E) :
    ∃ y : G, E.map (MulAut.conj y).toMonoidHom ≤ Q := by
  obtain ⟨S, hES⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
  refine ⟨g, ?_⟩
  have hgS : (g • S : Sylow p G).toSubgroup = S.toSubgroup.map (MulAut.conj g).toMonoidHom := rfl
  rw [hg] at hgS
  rw [hgS]
  exact Subgroup.map_mono hES

theorem exists_conj_le_sylow_of_transitive {Z : Type} [Group Z] [Finite Z] {p : ℕ} [Fact p.Prime]
    (Q : Sylow p Z) {U : Subgroup Z} (hUp : IsPGroup p U) :
    ∃ g : Z, U.map (MulAut.conj g).toMonoidHom ≤ (Q : Subgroup Z) := by
  obtain ⟨Q', hUQ'⟩ := hUp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Z Q Q'
  refine ⟨g⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ ((g • Q : Sylow p Z) : Subgroup Z) := by
    rw [hg]
    exact hUQ' hx
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx'
  simpa [MulAut.smul_def, MulAut.conj_apply] using hx'

theorem exists_conj_le_sylow_sub {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {H : Subgroup G} (hPH : (P : Subgroup G) ≤ H) {Q : Subgroup G} (hQH : Q ≤ H) (hQ : IsPGroup p Q) :
    ∃ c ∈ H, ∀ q ∈ Q, c * q * c⁻¹ ∈ (P : Subgroup G) := by
  classical
  have hp : IsPGroup p (Q.subgroupOf H) := hQ.of_equiv (Subgroup.subgroupOfEquivOfLe hQH).symm
  obtain ⟨T, hT⟩ := hp.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq H T (P.subtype hPH)
  refine ⟨c, c.2, fun q hq => ?_⟩
  have hqT : (⟨q, hQH hq⟩ : H) ∈ (T : Subgroup H) := hT (Subgroup.mem_subgroupOf.mpr hq)
  have hmem : MulAut.conj c (⟨q, hQH hq⟩ : H) ∈ ((c • T : Sylow p H) : Subgroup H) := by
    rw [Sylow.smul_def, Sylow.pointwise_smul_def]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hqT
  rw [hc, Sylow.coe_subtype, Subgroup.mem_subgroupOf] at hmem
  simpa using hmem

theorem exists_conj_le_sylow_two {Γ : Type*} [Group Γ] [Finite Γ] (Q : Sylow 2 Γ)
    {W : Subgroup Γ} (hW : IsPGroup 2 W) :
    ∃ c : Γ, ∀ x ∈ W, c * x * c⁻¹ ∈ (Q : Subgroup Γ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R, hR⟩ := hW.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ R Q
  refine ⟨g, fun x hx => ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hR hx

theorem exists_conj_mem_of_isPGroup {Y : Type} [Group Y] [Finite Y] {p : ℕ} [Fact p.Prime]
    {E₀ : Subgroup Y} (hE₀ : IsPGroup p E₀) (S : Sylow p Y) :
    ∃ g : Y, ∀ x ∈ E₀, g * x * g⁻¹ ∈ (S : Subgroup Y) := by
  obtain ⟨S₀, hS₀⟩ := hE₀.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y S₀ S
  refine ⟨g, fun x hx => ?_⟩
  have h1 : g * x * g⁻¹ ∈ ((g • S₀ : Sylow p Y) : Subgroup Y) := by
    rw [Sylow.coe_subgroup_smul]
    have := Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (S₀ : Subgroup Y) (hS₀ hx)
    simpa [MulAut.smul_def, MulAut.conj_apply] using this
  rwa [hg] at h1

theorem exists_conj_mem_of_pow {X : Type*} [Group X] [Finite X] (T : Sylow 2 X) {x : X}
    {n : ℕ} (hx : x ^ 2 ^ n = 1) : ∃ g : X, g * x * g⁻¹ ∈ (T : Subgroup X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx)
  have hP : IsPGroup 2 (Subgroup.zpowers x) := IsPGroup.of_card (n := k)
    (by rw [Nat.card_zpowers, hk])
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq X T Q
  refine ⟨g⁻¹, ?_⟩
  have h := hQ (Subgroup.mem_zpowers x)
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h
  simpa [MulAut.smul_def, mul_assoc] using h

theorem exists_conj_mem_sylow_of_isPGroup {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {P : Subgroup X} (hP : IsPGroup p P) (U : Sylow p X) :
    ∃ x : X, ∀ y ∈ P, x * y * x⁻¹ ∈ (U : Subgroup X) := by
  obtain ⟨U', hU'⟩ := hP.exists_le_sylow
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq X U' U
  refine ⟨x, fun y hy => ?_⟩
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]
  simpa [mul_assoc] using hU' hy

open scoped Pointwise in
open Subgroup in
theorem exists_conj_mem_sylow_of_orderOf {H : Type*} [Group H] [Finite H] {p : ℕ}
    [Fact p.Prime] (P : Sylow p H) {y : H} (hy : orderOf y = p) :
    ∃ c : H, c * y * c⁻¹ ∈ (P : Subgroup H) := by
  have hcard : Nat.card (zpowers y) = p ^ 1 := by rw [Nat.card_zpowers, hy, pow_one]
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card hcard).exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq H Q P
  refine ⟨c, ?_⟩
  have hmem : y ∈ (Q : Subgroup H) := hQ (mem_zpowers y)
  have h1 : MulAut.conj c • y ∈ MulAut.conj c • (Q : Subgroup H) :=
    smul_mem_pointwise_smul _ _ _ hmem
  rwa [← Sylow.coe_subgroup_smul, hc, MulAut.smul_def, MulAut.conj_apply] at h1

open scoped Pointwise in
set_option linter.unusedSectionVars false in
theorem exists_conj_mem_sylow_three' {H : Type*} [Group H] [Finite H] (P : Sylow 3 H) {s : H}
    (hs : orderOf s = 3) : ∃ g : H, g * s * g⁻¹ ∈ (P : Subgroup H) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsP : IsPGroup 3 (Subgroup.zpowers s) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hs, pow_one])
  obtain ⟨R, hR⟩ := hsP.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H R P
  refine ⟨g, ?_⟩
  have h1 : s ∈ (R : Subgroup H) := hR (Subgroup.mem_zpowers s)
  have h2 := Subgroup.smul_mem_pointwise_smul s (MulAut.conj g) (R : Subgroup H) h1
  have h3 : ((g • R : Sylow 3 H) : Subgroup H) = MulAut.conj g • (R : Subgroup H) := rfl
  rw [← h3, hg] at h2
  simpa [MulAut.smul_def] using h2

theorem exists_conj_sylow {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (Q₁ Q₂ : Sylow p K) :
    ∃ g : K, ∀ x : K, x ∈ (Q₂ : Subgroup K) ↔ g⁻¹ * x * g ∈ (Q₁ : Subgroup K) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q₁ Q₂
  refine ⟨g, fun x => ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def, mul_assoc]

theorem exists_le_map_conj_of_sylow {W : Type*} [Group W] [Finite W] (S : Sylow 2 W)
    {P : Subgroup W} (hP : IsPGroup 2 P) :
    ∃ g : W, P ≤ (S : Subgroup W).map (MulAut.conj g).toMonoidHom := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq W S Q
  refine ⟨g, fun x hx => ?_⟩
  have hxQ : x ∈ ((g • S : Sylow 2 W) : Subgroup W) := by rw [hg]; exact hQ hx
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hxQ
  obtain ⟨s, hs, rfl⟩ := hxQ
  exact ⟨s, hs, rfl⟩

theorem exists_map_conj_le {H : Type} [Group H] [Finite H] (P : Sylow 3 H) {K : Subgroup H}
    (hK : IsPGroup 3 K) :
    ∃ g : H, K.map (MulAut.conj g).toMonoidHom ≤ (P : Subgroup H) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ⟩ := hK.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q P
  refine ⟨g, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨x, hQ hx, rfl⟩

theorem exists_map_conj_le_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {E : Subgroup G} (hE : IsPGroup p E) :
    ∃ c : G, E.map (MulAut.conj c).toMonoidHom ≤ (P : Subgroup G) := by
  obtain ⟨Q, hEQ⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxQ : x ∈ ((g • P : Sylow p G) : Subgroup G) := by rw [hg]; exact hEQ hx
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hxQ
  obtain ⟨s, hs, hsx⟩ := hxQ
  rw [MulAut.smul_def, MulAut.conj_apply] at hsx
  have : (MulAut.conj g⁻¹).toMonoidHom x = s := by
    rw [← hsx]; simp; group
  rw [this]; exact hs

theorem exists_mulEquiv_map_sylow_eq {X Y : Type*} [Group X] [Group Y] [Finite X] {p : ℕ}
    [Fact p.Prime] (e₀ : X ≃* Y) (S : Sylow p X) (S' : Sylow p Y) :
    ∃ e : X ≃* Y, (S : Subgroup X).map e.toMonoidHom = S' := by
  have : Finite Y := Finite.of_equiv X e₀.toEquiv
  have hsurj : Function.Surjective e₀.toMonoidHom := e₀.surjective
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y (S.mapSurjective hsurj) S'
  refine ⟨e₀.trans (MulAut.conj g), ?_⟩
  have h : ((g • S.mapSurjective hsurj : Sylow p Y) : Subgroup Y) =
      ((S.mapSurjective hsurj : Sylow p Y) : Subgroup Y).map (MulAut.conj g).toMonoidHom := by
    ext x
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
    rfl
  rw [← hg, h, Sylow.coe_mapSurjective, Subgroup.map_map]
  rfl

open scoped Pointwise in
open Subgroup in
theorem exists_sylow_fixed {K : Type*} [Group K] [Finite K] {p : ℕ} (r : ℕ) [Fact p.Prime]
    [Fact r.Prime] {W E : Subgroup K} (hE : IsPGroup p E) (hEW : E ≤ normalizer (W : Set K))
    (hW : ¬ p ∣ Nat.card W) :
    ∃ T : Sylow r W, ∀ g ∈ E, ∀ y ∈ (T : Subgroup W).map W.subtype,
      g * y * g⁻¹ ∈ (T : Subgroup W).map W.subtype := by
  classical
  let φ : E →* MulAut W := (Subgroup.normalizerMonoidHom W).comp (Subgroup.inclusion hEW)
  let _inst : MulDistribMulAction E W := MulDistribMulAction.compHom W φ
  have hcard : ¬ p ∣ Nat.card (Sylow r W) := by
    intro h
    apply hW
    obtain P : Sylow r W := default
    exact h.trans ((Sylow.card_dvd_index P).trans (Subgroup.index_dvd_card _))
  obtain ⟨P, hP⟩ := hE.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r W) hcard
  refine ⟨P, fun g hg y hy => ?_⟩
  obtain ⟨x, hxP, rfl⟩ := Subgroup.mem_map.mp hy
  have h1 : (⟨g, hg⟩ : E) • P = P := hP ⟨g, hg⟩
  have h2 : ((⟨g, hg⟩ : E) • x : W) ∈ ((⟨g, hg⟩ : E) • (P : Subgroup W)) :=
    Subgroup.smul_mem_pointwise_smul x _ _ hxP
  have h3 : ((⟨g, hg⟩ : E) • (P : Subgroup W)) = (P : Subgroup W) := by
    rw [← Sylow.pointwise_smul_def, h1]
  rw [h3] at h2
  exact ⟨_, h2, rfl⟩

theorem exists_sylow_le_of_not_dvd_index {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {T : Subgroup G} (hT : ¬ p ∣ T.index) :
    ∃ S : Sylow p G, (S : Subgroup G) ≤ T := by
  obtain ⟨S₀⟩ : Nonempty (Sylow p T) := inferInstance
  have hS : IsPGroup p ((S₀ : Subgroup T).map T.subtype) := S₀.isPGroup.map T.subtype
  have hSi : ¬ p ∣ ((S₀ : Subgroup T).map T.subtype).index := by
    rw [Subgroup.index_map_subtype]
    exact fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim S₀.not_dvd_index hT
  exact ⟨hS.toSylow hSi, by
    rw [IsPGroup.toSylow_coe]
    exact Subgroup.map_subtype_le _⟩

theorem exists_sylow_le_of_odd_index {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hN : Odd N.index) : ∃ P : Sylow 2 G, (P : Subgroup G) ≤ N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q⟩ := Sylow.nonempty (p := 2) (G := N)
  have hQodd : Odd (Q : Subgroup N).index :=
    Nat.not_even_iff_odd.mp fun h => Q.not_dvd_index (even_iff_two_dvd.mp h)
  refine ⟨IsPGroup.toSylow (Q.isPGroup.map N.subtype) ?_, ?_⟩
  · rw [Subgroup.index_map_subtype, ← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr (hQodd.mul hN)
  · exact Subgroup.map_subtype_le (Q : Subgroup N)

theorem exists_sylow_map_eq_of_pow_three {G : Type*} [Group G] [Finite G] (u : MulAut G)
    (hu : u ^ 3 = 1) :
    ∃ S : Sylow 3 G, (S : Subgroup G).map u.toMonoidHom = S := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set H : Subgroup (MulAut G) := Subgroup.zpowers u with hH
  have hHp : IsPGroup 3 H := by
    have hord : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).1
      (by simpa using hord : orderOf u ∣ 3 ^ 1)
    exact IsPGroup.of_card (n := k) (by rw [hH, Nat.card_zpowers, hk])
  have hmod := hHp.card_modEq_card_fixedPoints (Sylow 3 G)
  have hsyl : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hfix : Nat.card (MulAction.fixedPoints H (Sylow 3 G)) ≡ 1 [MOD 3] := hmod.symm.trans hsyl
  have hne : Nonempty (MulAction.fixedPoints H (Sylow 3 G)) := by
    have hpos : 0 < Nat.card (MulAction.fixedPoints H (Sylow 3 G)) := by
      by_contra h0
      have : Nat.card (MulAction.fixedPoints H (Sylow 3 G)) = 0 := by omega
      rw [this] at hfix
      exact absurd (Nat.ModEq.symm hfix) (by decide)
    exact (Nat.card_pos_iff.1 hpos).1
  obtain ⟨⟨S, hS⟩⟩ := hne
  refine ⟨S, ?_⟩
  have h1 : (⟨u, Subgroup.mem_zpowers u⟩ : H) • S = S := hS ⟨u, Subgroup.mem_zpowers u⟩
  have h2 : (((⟨u, Subgroup.mem_zpowers u⟩ : H) • S : Sylow 3 G) : Subgroup G) = S :=
    congrArg (fun T : Sylow 3 G => (T : Subgroup G)) h1
  have h3 := (Sylow.pointwise_smul_def (g := (⟨u, Subgroup.mem_zpowers u⟩ : H)) (P := S)).symm.trans h2
  rw [Subgroup.pointwise_smul_def] at h3
  exact h3

theorem exists_sylow_mulEquiv {A B : Type*} [Group A] [Finite A] [Group B] (ψ : A ≃* B)
    (Q : Sylow 2 A) :
    ∃ Q' : Sylow 2 B, Nonempty (↥(Q : Subgroup A) ≃* ↥(Q' : Subgroup B)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Q.mapSurjective (f := ψ.toMonoidHom) ψ.surjective, ⟨?_⟩⟩
  exact ((Q : Subgroup A).equivMapOfInjective ψ.toMonoidHom ψ.injective).trans
    (MulEquiv.subgroupCongr (Sylow.coe_mapSurjective _ _).symm)

theorem exists_sylow_of_equiv {Γ G P : Type*} [Group Γ] [Group G] [Group P] [Finite P]
    (e : G ≃* P) (S : Sylow 2 P) (f : Γ ≃* ↥(S : Subgroup P)) :
    ∃ R : Sylow 2 G, Nonempty (Γ ≃* ↥(R : Subgroup G)) := by
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have hS : Function.Surjective e.symm.toMonoidHom := e.symm.surjective
  have eK : ↥(S : Subgroup P) ≃* ↥(S.mapSurjective hS : Subgroup G) :=
    (Subgroup.equivMapOfInjective _ _ e.symm.injective).trans
      (MulEquiv.subgroupCongr (Sylow.coe_mapSurjective hS S).symm)
  exact ⟨S.mapSurjective hS, ⟨f.trans eK⟩⟩

theorem exists_sylow_three_fixed {X : Type*} [Group X] [Finite X] {S : Subgroup (MulAut X)}
    (hS : IsPGroup 3 S) :
    ∃ P : Sylow 3 X, ∀ α ∈ S, (P : Subgroup X).map α.toMonoidHom = P := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnd : ¬ 3 ∣ Nat.card (Sylow 3 X) := by
    have h := card_sylow_modEq_one 3 X
    rintro ⟨k, hk⟩
    unfold Nat.ModEq at h
    rw [hk] at h
    omega
  obtain ⟨P, hP⟩ := hS.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 X) hnd
  refine ⟨P, fun α hα => ?_⟩
  have h2 : α • P = P := hP ⟨α, hα⟩
  have h3 := congrArg (fun Q : Sylow 3 X => (Q : Subgroup X)) h2
  simp only [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at h3
  exact h3

theorem exists_sylow_two_le_of_odd_index {H : Type u} [Group H] [Finite H]
    (H0 : Subgroup H) (hindex : Odd H0.index) :
    ∃ S : Sylow 2 H, (S : Subgroup H) ≤ H0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S0 : Sylow 2 H0 := Sylow.nonempty.some
  let S : Subgroup H := S0.map H0.subtype
  have hpS : IsPGroup 2 S := S0.isPGroup.map H0.subtype
  have hS : ¬ 2 ∣ S.index := by
    rw [Subgroup.index_map_subtype S0.1]
    exact Nat.prime_two.not_dvd_mul S0.not_dvd_index hindex.not_two_dvd_nat
  refine ⟨hpS.toSylow hS, ?_⟩
  rw [IsPGroup.toSylow_coe]
  exact Subgroup.map_subtype_le S0.1

theorem exists_yComponent_dvd_aux_map_subtype_smul {X : Type} [Group X] {q : ℕ} [Fact q.Prime]
    (M : Subgroup X) (g : M) (T : Sylow q M) :
    ((g • T : Sylow q M) : Subgroup M).map M.subtype =
      ((T : Subgroup M).map M.subtype).map (MulAut.conj (g : X)).toMonoidHom := by
  ext x
  simp only [Sylow.coe_subgroup_smul, Subgroup.mem_map,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨g⁻¹ * y * g, ?_, ?_⟩
    · refine ⟨g⁻¹ * y * g, ?_, rfl⟩
      simpa [MulAut.smul_def, MulAut.conj_apply] using hy
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨g * z * g⁻¹, ?_, ?_⟩
    · simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hz
    · simp [MulAut.conj_apply]

theorem index_modEq_one_of_normalizer_le {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) {Y : Subgroup G}
    (hN : Subgroup.normalizer ((P : Subgroup G) : Set G) ≤ Y) : Y.index ≡ 1 [MOD p] := by
  have hPY : (P : Subgroup G) ≤ Y := Subgroup.le_normalizer.trans hN
  have hG : (Subgroup.normalizer ((P : Subgroup G) : Set G)).index ≡ 1 [MOD p] := by
    have h := card_sylow_modEq_one (p := p) (G := G)
    rw [Sylow.card_eq_index_normalizer P] at h
    exact h
  have hY : (Subgroup.normalizer
      (((P : Subgroup G).subgroupOf Y : Subgroup Y) : Set Y)).index ≡ 1 [MOD p] := by
    have h := card_sylow_modEq_one (p := p) (G := Y)
    rw [Sylow.card_eq_index_normalizer (P.subtype hPY)] at h
    exact h
  rw [← Subgroup.subgroupOf_normalizer_eq hPY] at hY
  have hmul := Subgroup.relIndex_mul_index hN
  rw [← hmul] at hG
  have h1 := (hY.mul_right Y.index).symm.trans hG
  simpa using h1

theorem isCyclic_of_isPGroup_of_surjective {G G' : Type*} [Group G] [Finite G] [Group G']
    {f : G →* G'} (hf : Function.Surjective f) {p : ℕ} [Fact p.Prime]
    (hG : ∀ P : Sylow p G, IsCyclic (P : Subgroup G)) (Q : Subgroup G') (hQ : IsPGroup p Q) :
    IsCyclic Q := by
  have : Finite G' := Finite.of_surjective f hf
  obtain ⟨S', hS'⟩ := hQ.exists_le_sylow
  obtain ⟨S, rfl⟩ := Sylow.mapSurjective_surjective hf p S'
  have : IsCyclic (S : Subgroup G) := hG S
  have : IsCyclic ((S : Subgroup G).map f) :=
    isCyclic_of_surjective (f.subgroupMap S) (MonoidHom.subgroupMap_surjective f S)
  have hS'' : Q ≤ (S : Subgroup G).map f := by
    rw [← Sylow.coe_mapSurjective hf S]
    exact hS'
  exact Subgroup.isCyclic_of_le hS''

theorem isCyclic_sylow_of_mulEquiv {X Y : Type*} [Group X] [Group Y] [Finite X] {p : ℕ}
    [Fact p.Prime] (e : X ≃* Y) (hY : ∀ S : Sylow p Y, IsCyclic S) (S : Sylow p X) :
    IsCyclic S := by
  have h : IsCyclic ((S : Subgroup X).map e.toMonoidHom) :=
    hY (S.mapSurjective (f := e.toMonoidHom) e.surjective)
  exact isCyclic_of_surjective
    ((S : Subgroup X).equivMapOfInjective e.toMonoidHom e.injective).symm.toMonoidHom
    (MulEquiv.surjective _)

theorem isCyclic_sylow_three_of_not_dvd {S : Type*} [Group S] [Finite S]
    (h9 : ¬ 9 ∣ Nat.card S) (Q : Sylow 3 S) : IsCyclic Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hdvd : 3 ^ k ∣ Nat.card S := hk ▸ Subgroup.card_subgroup_dvd_card _
  have hk1 : k ≤ 1 := by
    by_contra h
    push Not at h
    exact h9 ((pow_dvd_pow 3 h).trans hdvd)
  interval_cases k
  · have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp (by rw [hk, pow_zero])).1
    infer_instance
  · exact isCyclic_of_prime_card (by rw [hk, pow_one])

theorem le_sylow_of_le_normalizer {G : Type*} [Group G] (S : Sylow 2 G) {K : Subgroup G}
    (hK : IsPGroup 2 K) (h : K ≤ Subgroup.normalizer ((S : Subgroup G) : Set G)) :
    K ≤ (S : Subgroup G) :=
  le_sup_left.trans
    (S.maximal_isPGroup.eq_of_ge (hK.to_sup_of_normal_right' S.isPGroup h) le_sup_right).le

theorem mem_commutator_of_mem_center {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) {z : G} (hz : z ∈ Subgroup.center G)
    (hzP : z ∈ (P : Subgroup G)) (hzc : z ∈ commutator G) :
    z ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  classical
  have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * z ^ k * g₀ ∈ (P : Subgroup G) →
      g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have hzk : z ^ k ∈ Subgroup.center G := Subgroup.pow_mem _ hz k
    rw [Subgroup.mem_center_iff.mp hzk g₀⁻¹, inv_mul_cancel_right]
  let φ : (P : Subgroup G) →* Group.Abelianization (P : Subgroup G) :=
    Group.Abelianization.of
  have htr := MonoidHom.transfer_eq_pow φ z key
  have htriv : φ.transfer z = 1 :=
    MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (φ.transfer) hzc)
  rw [htriv] at htr
  have hpow : (⟨z, hzP⟩ : (P : Subgroup G)) ^ (P : Subgroup G).index ∈
      commutator (P : Subgroup G) := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    have heq : (⟨z, hzP⟩ : (P : Subgroup G)) ^ (P : Subgroup G).index =
        ⟨z ^ (P : Subgroup G).index, MonoidHom.transfer_eq_pow_aux z key⟩ :=
      Subtype.ext (by simp)
    rw [heq]
    exact htr.symm
  have hcop : Nat.Coprime p (P : Subgroup G).index :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).mpr P.not_dvd_index
  have hgcd : ((P : Subgroup G).index).gcd (orderOf (⟨z, hzP⟩ : (P : Subgroup G))) = 1 :=
    (P.isPGroup.orderOf_coprime hcop _).symm
  have h := (Subgroup.zpowers_le.mpr hpow) (mem_zpowers_pow_iff.mpr hgcd)
  have hmap := Subgroup.mem_map_of_mem (P : Subgroup G).subtype h
  rwa [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at hmap

theorem mem_conj_sylow {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (g y : G) :
    y ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * y * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hs
  · intro h
    exact ⟨g⁻¹ * y * g, h, by simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]⟩

theorem mem_sylow_of_mem_normalizer {J : Type*} [Group J] (S : Sylow 2 J) {y : J}
    (hy : y ∈ Subgroup.normalizer ((S : Subgroup J) : Set J)) {k : ℕ} (hk : y ^ 2 ^ k = 1) :
    y ∈ (S : Subgroup J) := by
  have hP : IsPGroup 2 (Subgroup.zpowers y) := by
    rintro ⟨_, n, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (y ^ n) ^ 2 ^ k = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  have hmem : y ∈ Subgroup.zpowers y ⊓ (S : Subgroup J) := by
    rw [← hP.inf_normalizer_sylow S]
    exact ⟨Subgroup.mem_zpowers y, hy⟩
  exact hmem.2

theorem mem_sylow_of_normal {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (S : Sylow r G) [S.Normal] {g : G} (hg : ∃ n : ℕ, g ^ r ^ n = 1) : g ∈ S := by
  have hH : IsPGroup r ↥(Subgroup.zpowers g) := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨n, hn⟩ := hg
    refine ⟨n, Subtype.ext ?_⟩
    show (g ^ m) ^ r ^ n = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
  obtain ⟨S', hS'⟩ := hH.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G S S'
  rw [← hx, Sylow.smul_eq_of_normal] at hS'
  exact hS' (Subgroup.mem_zpowers g)

theorem mem_sylow_smul_iff {A : Type*} [Group A] {p : ℕ} (P : Sylow p A) (β x : A) :
    x ∈ ((β • P : Sylow p A) : Subgroup A) ↔ β⁻¹ * x * β ∈ (P : Subgroup A) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

theorem mem_sylow_smul_iff_inv_mul_mul_mem {H : Type*} [Group H] {p : ℕ} (P : Sylow p H) (g x : H) :
    x ∈ (g • P : Sylow p H) ↔ g⁻¹ * x * g ∈ P :=
  Subgroup.mem_pointwise_smul_iff_inv_smul_mem

theorem not_isCyclic_sylow_two_of_perfect {L : Type*} [Group L] [Finite L]
    (hperf : commutator L = ⊤) (heven : 2 ∣ Nat.card L) (T : Sylow 2 L) :
    ¬ IsCyclic (T : Subgroup L) := by
  intro hT
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmin : (Nat.card L).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr heven
  have hcomp := IsCyclic.isComplement' hmin hT
  have hker : (MonoidHom.transferSylow T (hT.normalizer_le_centralizer hmin)).ker = ⊤ := by
    refine eq_top_iff.mpr (hperf ▸ (commutator_def L) ▸ Subgroup.commutator_le.mpr ?_)
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    have := IsCyclic.isMulCommutative (α := (T : Subgroup L))
    exact mul_comm' _ _
  rw [hker, Subgroup.isComplement'_top_left] at hcomp
  exact T.ne_bot_of_dvd_card heven hcomp

theorem not_isMulCommutative_sylow_of_perfect {R : Type*} [Group R] [Finite R] {p : ℕ}
    [Fact p.Prime] (hperf : commutator R = ⊤) {z : R} (hz : z ∈ Subgroup.center R)
    (hzp : orderOf z = p) (P : Sylow p R) : ¬ IsMulCommutative (P : Subgroup R) := by
  intro hcomm
  classical
  let H : Subgroup R := P
  have : H.FiniteIndex := inferInstance
  let ϕ : H →* Group.Abelianization H := Group.Abelianization.of
  let T : R →* Group.Abelianization H := MonoidHom.transfer ϕ
  have hT : T z = 1 := by
    have hz' : z ∈ commutator R := by rw [hperf]; trivial
    exact MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker T hz')
  have key : ∀ (k : ℕ) (g₀ : R), g₀⁻¹ * z ^ k * g₀ ∈ H → g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have hc : z ^ k ∈ Subgroup.center R := Subgroup.pow_mem _ hz k
    rw [Subgroup.mem_center_iff] at hc
    rw [hc g₀⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h1 := MonoidHom.transfer_eq_pow ϕ z key
  have hinj : Function.Injective ϕ := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of]
    exact (commutator_eq_bot_iff H).2 hcomm
  have hpow : ((⟨z ^ H.index, MonoidHom.transfer_eq_pow_aux z key⟩ : H)) = 1 := by
    apply hinj
    rw [← h1, map_one]
    exact hT
  have hdvd : p ∣ H.index := by
    have h2 : z ^ H.index = 1 := congrArg Subtype.val hpow
    rw [← hzp]
    exact orderOf_dvd_of_pow_eq_one h2
  exact Sylow.not_dvd_index P hdvd

theorem sylow_equiv {Y : Type} [Group Y] [Finite Y] (S₁ S₂ : Sylow 2 Y) :
    Nonempty (↥(S₁ : Subgroup Y) ≃* ↥(S₂ : Subgroup Y)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y S₁ S₂
  exact ⟨(S₁.equivSMul g).trans (MulEquiv.subgroupCongr (congrArg Sylow.toSubgroup hg))⟩

theorem sylow_smul_subgroup_eq {group : Type*} [Group group]
    (prime : ℕ) (sylow : Sylow prime group) (element : group) :
    ((element • sylow : Sylow prime group) : Subgroup group) =
      (sylow : Subgroup group).map (MulAut.conj element).toMonoidHom := by
  ext acting
  change acting ∈ ((element • sylow : Sylow prime group) : Set group) ↔ _
  rw [Sylow.coe_smul]
  rfl

section

open Finset
variable {G : Type*} [Group G]

set_option maxRecDepth 400000 in
theorem sylow_eq_zpowers [Finite G] {p : ℕ} [Fact p.Prime] (hN : ¬p ^ 2 ∣ Nat.card G) {x : G}
    (hx : orderOf x = p) (P : Sylow p G) (hP : Subgroup.zpowers x ≤ P) :
    (P : Subgroup G) = Subgroup.zpowers x := by
  have hzc : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hPc := Sylow.card_eq_multiplicity P
  have hdvd : p ∣ Nat.card P := by
    have h := Subgroup.card_dvd_of_le hP
    rwa [hzc] at h
  have hk : Nat.factorization (Nat.card G) p ≤ 1 := by
    by_contra h
    apply hN
    have h2 : p ^ 2 ∣ Nat.card P := by
      rw [hPc]
      exact pow_dvd_pow p (by omega)
    exact h2.trans (Subgroup.card_subgroup_dvd_card _)
  have hPp : Nat.card P ∣ p := by
    rw [hPc]
    exact (pow_dvd_pow p hk).trans (by rw [pow_one])
  have hPeq : Nat.card P = p := Nat.dvd_antisymm hPp hdvd
  exact (Subgroup.eq_of_le_of_card_ge hP (by rw [hPeq, hzc])).symm

end

section

open Subgroup
variable {G : Type*} [Group G] {α : MulAut G} {p : ℕ}

theorem smul_smul_sylow (α : MulAut G) (y : G) (P : Sylow p G) :
    α • (y • P) = α y • (α • P) := by
  rw [Sylow.smul_def, Sylow.smul_def (g := α y), ← mul_smul, ← mul_smul]
  congr 1
  refine MulEquiv.ext fun z => ?_
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem isMulCommutative_of_isPGroup {P : Sylow 3 G} (hPab : IsMulCommutative (P : Subgroup G))
    {Q : Subgroup G} (hQ : IsPGroup 3 Q) : IsMulCommutative Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P', hP'⟩ := hQ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have h : ((g • P : Sylow 3 G) : Subgroup G) = (P' : Subgroup G) := by rw [hg]
  rw [Sylow.coe_subgroup_smul] at h
  have hcomm : ∀ a b : G, a ∈ (P' : Subgroup G) → b ∈ (P' : Subgroup G) → a * b = b * a := by
    intro a b ha hb
    rw [← h, Subgroup.mem_smul_pointwise_iff_exists] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hab : a' * b' = b' * a' :=
      congrArg Subtype.val ((IsMulCommutative.is_comm (M := (P : Subgroup G))).comm ⟨a', ha'⟩
        ⟨b', hb'⟩)
    show g * a' * g⁻¹ * (g * b' * g⁻¹) = g * b' * g⁻¹ * (g * a' * g⁻¹)
    calc g * a' * g⁻¹ * (g * b' * g⁻¹) = g * (a' * b') * g⁻¹ := by group
      _ = g * (b' * a') * g⁻¹ := by rw [hab]
      _ = g * b' * g⁻¹ * (g * a' * g⁻¹) := by group
  exact IsMulCommutative.of_comm fun a b => Subtype.ext (hcomm a b (hP' a.2) (hP' b.2))

theorem weakClosed_sylow {P : Sylow 3 G} {x : G}
    (hwc : ∀ g : G, (zpowers x).map (MulAut.conj g).toMonoidHom ≤ (P : Subgroup G) →
      (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x)
    (Q : Sylow 3 G) (hxQ : x ∈ (Q : Subgroup G)) (g : G)
    (hg : (zpowers x).map (MulAut.conj g).toMonoidHom ≤ (Q : Subgroup G)) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x := by
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P Q
  have h : ((c • P : Sylow 3 G) : Subgroup G) = (Q : Subgroup G) := by rw [hc]
  rw [Sylow.coe_subgroup_smul] at h
  have hmem : ∀ y ∈ (Q : Subgroup G), c⁻¹ * y * c ∈ (P : Subgroup G) := by
    intro y hy
    rw [← h, Subgroup.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have : c⁻¹ * (c * z * c⁻¹) * c = z := by group
    show c⁻¹ * (c * z * c⁻¹) * c ∈ (P : Subgroup G)
    rw [this]
    exact hz
  have h1 : (zpowers x).map (MulAut.conj (c⁻¹ * g)).toMonoidHom ≤ (P : Subgroup G) := by
    rintro _ ⟨z, hz, rfl⟩
    have hgz : g * z * g⁻¹ ∈ (Q : Subgroup G) := hg ⟨z, hz, rfl⟩
    have := hmem _ hgz
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, inv_inv]
    simpa [mul_assoc] using this
  have h2 : (zpowers x).map (MulAut.conj c⁻¹).toMonoidHom ≤ (P : Subgroup G) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (Q : Subgroup G) := zpowers_le.mpr hxQ hz
    have := hmem _ hz'
    simpa [MulAut.conj_apply] using this
  have e1 := hwc _ h1
  have e2 := hwc _ h2
  have e3 : (zpowers x).map (MulAut.conj (c⁻¹ * g)).toMonoidHom =
      ((zpowers x).map (MulAut.conj g).toMonoidHom).map (MulAut.conj c⁻¹).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext y
    simp
  apply Subgroup.map_injective (f := (MulAut.conj c⁻¹).toMonoidHom) (MulAut.conj c⁻¹).injective
  rw [← e3, e1, e2]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] {P : Sylow p G} {x : G}

theorem weakClosed_sylow_p {P : Sylow p G} {x : G}
    (hwc : ∀ g : G, (zpowers x).map (MulAut.conj g).toMonoidHom ≤ (P : Subgroup G) →
      (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x)
    (Q : Sylow p G) (hxQ : x ∈ (Q : Subgroup G)) (g : G)
    (hg : (zpowers x).map (MulAut.conj g).toMonoidHom ≤ (Q : Subgroup G)) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x := by
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P Q
  have h : ((c • P : Sylow p G) : Subgroup G) = (Q : Subgroup G) := by rw [hc]
  rw [Sylow.coe_subgroup_smul] at h
  have hmem : ∀ y ∈ (Q : Subgroup G), c⁻¹ * y * c ∈ (P : Subgroup G) := by
    intro y hy
    rw [← h, Subgroup.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have : c⁻¹ * (c * z * c⁻¹) * c = z := by group
    show c⁻¹ * (c * z * c⁻¹) * c ∈ (P : Subgroup G)
    rw [this]
    exact hz
  have h1 : (zpowers x).map (MulAut.conj (c⁻¹ * g)).toMonoidHom ≤ (P : Subgroup G) := by
    rintro _ ⟨z, hz, rfl⟩
    have hgz : g * z * g⁻¹ ∈ (Q : Subgroup G) := hg ⟨z, hz, rfl⟩
    have := hmem _ hgz
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, inv_inv]
    simpa [mul_assoc] using this
  have h2 : (zpowers x).map (MulAut.conj c⁻¹).toMonoidHom ≤ (P : Subgroup G) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (Q : Subgroup G) := zpowers_le.mpr hxQ hz
    have := hmem _ hz'
    simpa [MulAut.conj_apply] using this
  have e1 := hwc _ h1
  have e2 := hwc _ h2
  have e3 : (zpowers x).map (MulAut.conj (c⁻¹ * g)).toMonoidHom =
      ((zpowers x).map (MulAut.conj g).toMonoidHom).map (MulAut.conj c⁻¹).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext y
    simp
  apply Subgroup.map_injective (f := (MulAut.conj c⁻¹).toMonoidHom) (MulAut.conj c⁻¹).injective
  rw [← e3, e1, e2]

end

section

open Subgroup
variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]

omit [Finite H] in
theorem exists_sylow_eq (hp2 : ¬ p ^ 2 ∣ Nat.card H) (P : Subgroup H) (hP : Nat.card P = p) :
    ∃ S : Sylow p H, (S : Subgroup H) = P := by
  have hPp : IsPGroup p P := IsPGroup.of_card (n := 1) (by rw [hP, pow_one])
  have hidx : ¬ p ∣ P.index := by
    intro h
    apply hp2
    have := Subgroup.card_mul_index P
    rw [hP] at this
    rw [← this, pow_two]
    exact mul_dvd_mul_left p h
  exact ⟨hPp.toSylow hidx, rfl⟩

end

section

open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem fu_mem_of_normalizer (P : Sylow 2 K) {w : K}
    (hw : w ∈ normalizer ((P : Subgroup K) : Set K)) (hw2 : w * w = 1) :
    w ∈ (P : Subgroup K) := by
  have hp : IsPGroup 2 (zpowers w) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hw2))
  have hmem : w ∈ zpowers w ⊓ normalizer (P : Set K) := Subgroup.mem_inf.2 ⟨mem_zpowers w, hw⟩
  rw [hp.inf_normalizer_sylow P] at hmem
  exact (Subgroup.mem_inf.1 hmem).2

end

section

open Subgroup
variable {W : Type*} {V : Type*} [Group W] [Group V] [Finite W]

theorem map_sylow_comap (π : W →* V) (hπ : Function.Surjective π) {q : ℕ}
    [Fact q.Prime] {R : Subgroup V} (hR : IsPGroup q R) (S : Sylow q (R.comap π)) :
    ((S : Subgroup (R.comap π)).map (R.comap π).subtype).map π = R := by
  classical
  let f : (R.comap π) →* R := (π.comp (R.comap π).subtype).codRestrict R (fun x => x.2)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hπ (y : V)
    exact ⟨⟨x, by change π x ∈ R; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
  have htop : (S.mapSurjective hf : Subgroup R) = ⊤ :=
    top_le_iff.mp ((S.mapSurjective hf).maximal_isPGroup.2
      (hR.of_equiv Subgroup.topEquiv.symm) le_top)
  ext y
  constructor
  · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩
    exact s.2
  · intro hy
    have hmem : (⟨y, hy⟩ : R) ∈ (S.mapSurjective hf : Subgroup R) := htop ▸ Subgroup.mem_top _
    rw [Sylow.coe_mapSurjective] at hmem
    obtain ⟨s, hs, hsy⟩ := hmem
    exact ⟨s, ⟨s, hs, rfl⟩, congrArg Subtype.val hsy⟩

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem conj_mem_of_smul_eq {p : ℕ} {K : Subgroup X} {T T' : Sylow p K} {c : K}
    (hc : c • T' = T) {y : K} (hy : y ∈ (T' : Subgroup K)) : c * y * c⁻¹ ∈ (T : Subgroup K) := by
  have h1 : MulAut.conj c • y ∈ ((c • T' : Sylow p K) : Subgroup K) := by
    rw [Sylow.coe_subgroup_smul]
    exact smul_mem_pointwise_smul _ _ _ hy
  rwa [hc, MulAut.smul_def, MulAut.conj_apply] at h1

theorem exists_sylow_eq_of_normalizer {Z : Subgroup X} (hZ : IsPGroup 2 Z)
    (h : ∀ x ∈ normalizer (Z : Set X), (∃ k : ℕ, x ^ 2 ^ k = 1) → x ∈ Z) :
    ∃ S : Sylow 2 X, (S : Subgroup X) = Z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hZP⟩ := hZ.exists_le_sylow
  refine ⟨P, le_antisymm ?_ hZP⟩
  by_contra hPZ
  have hlt : Z.subgroupOf P < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hPZ ?_
    intro x hx
    have := (Subgroup.subgroupOf_eq_top.mp htop)
    exact this hx
  have : Group.IsNilpotent (P : Subgroup X) := P.isPGroup.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := (P : Subgroup X))
  have hlt2 := hnc _ hlt
  obtain ⟨y, hyN, hyZ⟩ := exists_mem_notMem_of_lt hlt2
  refine hyZ ?_
  have hy2 : ∃ k : ℕ, (y : X) ^ 2 ^ k = 1 := by
    obtain ⟨k, hk⟩ := P.isPGroup y
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hyn : (y : X) ∈ normalizer (Z : Set X) := by
    rw [Subgroup.mem_normalizer_iff] at hyN ⊢
    intro x
    constructor
    · intro hx
      have hxP : x ∈ (P : Subgroup X) := hZP hx
      have := (hyN ⟨x, hxP⟩).mp (by simpa [Subgroup.mem_subgroupOf] using hx)
      simpa [Subgroup.mem_subgroupOf] using this
    · intro hx
      have hxP : x ∈ (P : Subgroup X) := by
        have h1 : (y : X) * x * (y : X)⁻¹ ∈ (P : Subgroup X) := hZP hx
        have := (P : Subgroup X).mul_mem ((P : Subgroup X).mul_mem
          ((P : Subgroup X).inv_mem y.2) h1) y.2
        simpa [mul_assoc] using this
      have := (hyN ⟨x, hxP⟩).mpr (by simpa [Subgroup.mem_subgroupOf] using hx)
      simpa [Subgroup.mem_subgroupOf] using this
  exact Subgroup.mem_subgroupOf.mpr (h _ hyn hy2)

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem exists_pow_eq_one_of_mem_sylow (P : Sylow 2 X) {t : X} (htP : t ∈ (P : Subgroup X)) :
    ∃ k : ℕ, t ^ 2 ^ k = 1 := by
  obtain ⟨k, hk⟩ := P.isPGroup ⟨t, htP⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem coe_smul_sylow_eq_map {p : ℕ} [Fact p.Prime] (g : G) (P : Sylow p G) :
    ((g • P : Sylow p G) : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, ← MulAut.smul_def, smul_inv_smul]
  · rintro ⟨y, hy, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, ← MulAut.smul_def, inv_smul_smul]
    exact hy

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem card_sylow_eq_of_le (S : Sylow 2 G) {C : Subgroup G} (hSC : (S : Subgroup G) ≤ C) :
    Nat.card ↥(S : Subgroup G) = 2 ^ (Nat.card ↥C).factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Sylow.card_eq_multiplicity (S.subtype hSC)
  rw [Sylow.coe_subtype] at h
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSC).toEquiv]
  exact h

theorem exists_conj_mem_sylow' (P : Sylow 2 G) {g : G} (hg : IsPGroup 2 (zpowers g)) :
    ∃ c : G, c * g * c⁻¹ ∈ (P : Subgroup G) := by
  obtain ⟨Q, hQ⟩ := hg.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨c, ?_⟩
  have h1 : g ∈ (Q : Subgroup G) := hQ (mem_zpowers g)
  have h3 : ((c • Q : Sylow 2 G) : Subgroup G) = MulAut.conj c • (Q : Subgroup G) :=
    Sylow.coe_subgroup_smul
  have h4 : c * g * c⁻¹ ∈ ((c • Q : Sylow 2 G) : Subgroup G) := by
    rw [h3, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨g, h1, by simp [MulAut.conj_apply]⟩
  rw [hc] at h4
  exact h4

theorem exists_sylow_two_normalized {Γ B : Subgroup G} (hB : IsPGroup 3 B)
    (hBΓ : B ≤ normalizer (Γ : Set G)) (hΓ : ¬ 3 ∣ Nat.card Γ) :
    ∃ P : Sylow 2 Γ, B ≤ normalizer ((((P : Subgroup Γ).map Γ.subtype : Subgroup G)) : Set G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MulDistribMulAction B Γ := MulDistribMulAction.compHom Γ (Subgroup.inclusion hBΓ)
  have hcard := hB.card_modEq_card_fixedPoints (Sylow 2 Γ)
  obtain ⟨P, hP⟩ : (MulAction.fixedPoints B (Sylow 2 Γ)).Nonempty := by
    rcases (MulAction.fixedPoints B (Sylow 2 Γ)).eq_empty_or_nonempty with h | h
    · exfalso
      rw [h] at hcard
      have h0' : Nat.card (Sylow 2 Γ) ≡ 0 [MOD 3] := by simpa using hcard
      have h0 : 3 ∣ Nat.card (Sylow 2 Γ) := Nat.modEq_zero_iff_dvd.mp h0'
      obtain ⟨Q⟩ : Nonempty (Sylow 2 Γ) := inferInstance
      exact hΓ ((h0.trans (Sylow.card_dvd_index Q)).trans (Subgroup.index_dvd_card _))
    · exact h
  refine ⟨P, fun b hb => mem_normalizer_fintype ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hfix : (⟨b, hb⟩ : B) • P = P := hP ⟨b, hb⟩
  have hmem : (⟨b, hb⟩ : B) • x ∈ (⟨b, hb⟩ : B) • (P : Subgroup Γ) :=
    Subgroup.smul_mem_pointwise_smul _ _ _ hx
  have hsub : (((⟨b, hb⟩ : B) • P : Sylow 2 Γ) : Subgroup Γ) =
      (⟨b, hb⟩ : B) • (P : Subgroup Γ) := Sylow.pointwise_smul_def
  rw [← hsub, hfix] at hmem
  exact ⟨_, hmem, rfl⟩

end

section

open scoped Pointwise
open Subgroup
variable {K : Type*} [Group K] [Finite K]

theorem exists_map_conj_eq (S₀ S : Sylow 2 K) :
    ∃ g : K, (S : Subgroup K) = (S₀ : Subgroup K).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K S₀ S
  refine ⟨g, ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul]
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map_equiv]
  simp [MulAut.smul_def, mul_assoc]

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem sylow_subtype_smul_image (p : ℕ) (Y : Subgroup G)
    (P : Sylow p Y) (a : Y) :
    ((a • P : Sylow p Y) : Subgroup Y).map Y.subtype =
      ((P : Subgroup Y).map Y.subtype).map (MulAut.conj (a : G)).toMonoidHom := by
  change ((P : Subgroup Y).map (MulAut.conj a).toMonoidHom).map Y.subtype = _
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end

section

open scoped Pointwise
variable {K : Type*} [Group K]

theorem exists_sylow_two_fixed [Finite K] (α : MulAut K) (hα : α * α = 1) :
    ∃ S : Sylow 2 K, α • S = S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (Sylow 2 K) := Fintype.ofFinite _
  let f : Function.End (Sylow 2 K) := fun S => α • S
  have hf : f ^ 2 ^ 1 = 1 := by
    funext S
    show α • α • S = S
    rw [smul_smul, hα, one_smul]
  have h := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1) hf
  have h1 := card_sylow_modEq_one 2 K
  rw [Nat.card_eq_fintype_card] at h1
  by_contra hne
  push Not at hne
  have hempty : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun S => hne S.1 S.2⟩
  rw [hempty] at h
  have h2 := h.symm.trans h1
  exact absurd h2 (by decide)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G] {C : Subgroup G}

theorem card_le_two_of_sylow (hC : ∀ S : Sylow 2 C, Nat.card S = 2) {P : Subgroup G}
    (hPC : P ≤ C) (hP : IsPGroup 2 P) : Nat.card P ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP' : IsPGroup 2 (P.subgroupOf C) := hP.of_equiv (subgroupOfEquivOfLe hPC).symm
  obtain ⟨S, hS⟩ := hP'.exists_le_sylow
  calc Nat.card P = Nat.card (P.subgroupOf C) :=
        Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv.symm
    _ ≤ Nat.card S := card_le_of_le hS
    _ = 2 := hC S

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem mem_sylow_of_commute {p : ℕ} [Fact p.Prime] (P : Sylow p G) {x : G} {k : ℕ}
    (hx : x ^ p ^ k = 1) (hc : ∀ s ∈ (P : Subgroup G), s * x = x * s) :
    x ∈ (P : Subgroup G) := by
  have hz : IsPGroup p (Subgroup.zpowers x) := by
    refine IsPGroup.of_card_dvd_pow (n := k) ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hx
  have hnorm : (P : Subgroup G) ≤ Subgroup.normalizer ((Subgroup.zpowers x : Subgroup G) : Set G) := by
    intro s hs
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro z hz'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz'
    exact ((Commute.zpow_right (show Commute s x from hc s hs) i).eq).symm
  have hQ : IsPGroup p ((P : Subgroup G) ⊔ Subgroup.zpowers x : Subgroup G) :=
    P.isPGroup.to_sup_of_normal_right' hz hnorm
  have hQeq : ((P : Subgroup G) ⊔ Subgroup.zpowers x : Subgroup G) = (P : Subgroup G) :=
    (P.maximal_isPGroup.eq_of_le hQ le_sup_left).symm
  rw [← hQeq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

end

section

open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

theorem exists_le_conj_sylow [Finite G] {p : ℕ} [Fact p.Prime] {Y Q : Subgroup G}
    (P : Sylow p Y) (hQY : Q ≤ Y) (hQ : IsPGroup p Q) :
    ∃ y ∈ Y, Q ≤ ((P : Subgroup Y).map Y.subtype).map (MulAut.conj y).toMonoidHom := by
  have hT : IsPGroup p (Q.subgroupOf Y) := hQ.comap_of_injective Y.subtype Y.subtype_injective
  obtain ⟨R, hTR⟩ := IsPGroup.exists_le_sylow hT
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq Y P R
  have hR : ((R : Subgroup Y).map Y.subtype) =
      ((P : Subgroup Y).map Y.subtype).map (MulAut.conj (y : G)).toMonoidHom := by
    rw [← hy, Sylow.coe_subgroup_smul]
    ext z
    simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, ⟨b, hb, rfl⟩, by simp [MulAut.smul_def, MulAut.conj_apply]⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, by simp [MulAut.smul_def, MulAut.conj_apply]⟩
  refine ⟨y, y.2, ?_⟩
  rw [← hR]
  intro z hz
  exact ⟨⟨z, hQY hz⟩, hTR (Subgroup.mem_subgroupOf.mpr hz), rfl⟩

end

section

variable {G : Type*} [Group G]

theorem exists_sylow_eq_map_of_normalizer_le [Finite G] {p : ℕ} [Fact p.Prime] {M : Subgroup G}
    (P : Sylow p M)
    (hN : Subgroup.normalizer (((P : Subgroup M).map M.subtype : Subgroup G) : Set G) ≤ M) :
    ∃ Q : Sylow p G, (Q : Subgroup G) = (P : Subgroup M).map M.subtype := by
  set P₀ : Subgroup G := (P : Subgroup M).map M.subtype with hP₀
  have hP₀p : IsPGroup p P₀ := P.isPGroup.map M.subtype
  obtain ⟨n, hn⟩ := hP₀p.exists_card_eq
  have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient hn
  have hPM : P₀.subgroupOf M = (P : Subgroup M) :=
    Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _
  have hrel : ¬ p ∣ P₀.relIndex (Subgroup.normalizer (P₀ : Set G)) := by
    intro h
    have h1 := Subgroup.relIndex_mul_relIndex P₀ (Subgroup.normalizer (P₀ : Set G)) M
      Subgroup.le_normalizer hN
    have h2 : p ∣ P₀.relIndex M := h1 ▸ Dvd.dvd.mul_right h _
    rw [Subgroup.relIndex, hPM] at h2
    exact P.not_dvd_index h2
  have hidx : ¬ p ∣ P₀.index := by
    intro h
    apply hrel
    have h' : p ∣ Nat.card (G ⧸ P₀) := by rwa [← Subgroup.index_eq_card]
    exact (hmod.dvd_iff (dvd_refl p)).mpr h'
  exact ⟨hP₀p.toSylow hidx, rfl⟩

end

section

variable {G : Type} [Group G]

theorem exists_conj_into_sylow [Finite G] (S : Sylow 2 G) {H : Subgroup G}
    (hSH : (S : Subgroup G) ≤ H) {x : G} (hxH : x ∈ H) (hx2 : IsPGroup 2 (Subgroup.zpowers x)) :
    ∃ m ∈ H, m * x * m⁻¹ ∈ (S : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S' : Sylow 2 H := S.subtype hSH
  have hW : IsPGroup 2 ((Subgroup.zpowers x).subgroupOf H) :=
    hx2.of_equiv (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hxH)).symm
  obtain ⟨P, hP⟩ := hW.exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq H P S'
  refine ⟨(m : G), m.2, ?_⟩
  have hxP : (⟨x, hxH⟩ : H) ∈ (P : Subgroup H) :=
    hP (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers x))
  have hmem : MulAut.conj m (⟨x, hxH⟩ : H) ∈ ((m • P : Sylow 2 H) : Subgroup H) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hxP
  rw [hm] at hmem
  have hmem' : MulAut.conj m (⟨x, hxH⟩ : H) ∈ (S : Subgroup G).subgroupOf H := by
    rw [← Sylow.coe_subtype S hSH]
    exact hmem
  exact hmem'

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_le_sylow (T : Sylow 2 G) {S : Subgroup G} (hS : IsPGroup 2 S) :
    Nat.card S ≤ Nat.card (T : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R, hR⟩ := hS.exists_le_sylow
  calc Nat.card S ≤ Nat.card (R : Subgroup G) := Subgroup.card_le_of_le hR
    _ = Nat.card (T : Subgroup G) := by rw [R.card_eq_multiplicity, T.card_eq_multiplicity]

theorem card_sylow_three_of_card_504 (hcard : Nat.card G = 504) (T : Sylow 3 G) :
    Nat.card (T : Subgroup G) = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Sylow.card_eq_multiplicity, hcard]
  have h : (504 : ℕ) = 3 ^ 2 * 56 := by norm_num
  rw [Nat.factorization_def _ Nat.prime_three, h, Nat.multiplicity_mul (by norm_num) (by norm_num),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by norm_num)]
  norm_num

theorem r_exists_conj_le_sylow {P : Subgroup G} (hP : IsPGroup 2 P) (S : Sylow 2 G) :
    ∃ g : G, ∀ x ∈ P, g⁻¹ * x * g ∈ (S : Subgroup G) := by
  obtain ⟨Q, hPQ⟩ := hP.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
  refine ⟨g, fun x hx => ?_⟩
  have hxQ : x ∈ ((g • S : Sylow 2 G) : Subgroup G) := by
    rw [hg]
    exact hPQ hx
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxQ
  simpa [MulAut.smul_def] using hxQ

end

section

variable {K : Type*} [Group K]

theorem mem_sylow_of_mem_normalizer_of_mul_self (P : Sylow 2 K) {x : K}
    (hx : x ∈ Subgroup.normalizer ((P : Subgroup K) : Set K)) (hx2 : x * x = 1) :
    x ∈ (P : Subgroup K) := by
  have hdvd : orderOf x ∣ 2 ^ 1 := orderOf_dvd_of_pow_eq_one (by rw [pow_one, pow_two, hx2])
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hp : IsPGroup 2 (Subgroup.zpowers x) := IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
  have hmax := P.maximal_isPGroup.eq_of_ge (IsPGroup.to_sup_of_normal_right' hp P.isPGroup
    (Subgroup.zpowers_le.2 hx)) le_sup_right
  have hmem : x ∈ Subgroup.zpowers x ⊔ (P : Subgroup K) :=
    Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  rwa [hmax] at hmem

end

section

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

theorem exists_pow_mem_of_mem_normalizer (P : Sylow p K) {n : K}
    (hn : n ∈ Subgroup.normalizer (P : Set K)) :
    ∃ m : ℕ, ¬ p ∣ m ∧ n ^ m ∈ (P : Subgroup K) := by
  refine ⟨(P : Subgroup K).relIndex (Subgroup.normalizer (P : Set K)), fun hdvd => ?_, ?_⟩
  · refine P.not_dvd_index ?_
    rw [← Subgroup.relIndex_mul_index Subgroup.le_normalizer]
    exact dvd_mul_of_dvd_left hdvd _
  · have : ((P : Subgroup K).subgroupOf (Subgroup.normalizer (P : Set K))).Normal :=
      Subgroup.normal_in_normalizer
    have h := Subgroup.pow_index_mem
      ((P : Subgroup K).subgroupOf (Subgroup.normalizer (P : Set K))) ⟨n, hn⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at h
    exact h

end

section

variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem mem_smul_sylow {P : Sylow 2 K} {k z : K} :
    z ∈ ((k • P : Sylow 2 K) : Subgroup K) ↔ k⁻¹ * z * k ∈ (P : Subgroup K) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]

end

section

variable {Y : Type*} [Group Y] [Finite Y]

theorem exists_mul_mem_normalizer_of_sylow {p : ℕ} [Fact p.Prime]
    {U : Subgroup Y} (P : Sylow p U) {g : Y} (hg : g ∈ Subgroup.normalizer (U : Set Y)) :
    ∃ u ∈ U, u * g ∈
      Subgroup.normalizer ((((P : Subgroup U).map U.subtype : Subgroup Y)) : Set Y) := by
  set σ : MulAut U := U.normalizerMonoidHom ⟨g, hg⟩ with hσ
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq U (σ • P) P
  refine ⟨u, u.2, Subgroup.mem_normalizer_fintype fun x hx => ?_⟩
  obtain ⟨y, hyP, rfl⟩ := hx
  have hσy : (σ y : Y) = g * y * g⁻¹ := rfl
  have h1 : σ y ∈ ((σ • P : Sylow p U) : Subgroup U) := by
    rw [Sylow.pointwise_smul_def]
    exact ⟨y, hyP, rfl⟩
  have h2 : u * σ y * u⁻¹ ∈ ((u • (σ • P) : Sylow p U) : Subgroup U) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact ⟨σ y, h1, rfl⟩
  rw [hu] at h2
  refine ⟨u * σ y * u⁻¹, h2, ?_⟩
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, hσy, mul_inv_rev]
  group

end

section

variable {Γ : Type} [Group Γ]

theorem sylow_of_card_two [Finite Γ] {K : Subgroup Γ} {k : ℕ} (hK : Nat.card K = 2 ^ k)
    (hnd : ¬ 2 ^ (k + 1) ∣ Nat.card Γ) : ∃ S : Sylow 2 Γ, S.toSubgroup = K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨K, IsPGroup.of_card (n := k) hK, ?_⟩, rfl⟩
  intro R hR hle
  obtain ⟨m, hm⟩ := hR.exists_card_eq
  have hdvd : Nat.card R ∣ Nat.card Γ := Subgroup.card_subgroup_dvd_card R
  rw [hm] at hdvd
  have hmk : m ≤ k := by
    by_contra hc
    push Not at hc
    exact hnd ((pow_dvd_pow 2 (by omega)).trans hdvd)
  have hRK : Nat.card R ≤ Nat.card K := by
    rw [hm, hK]
    exact Nat.pow_le_pow_right (by norm_num) hmk
  exact (Subgroup.eq_of_le_of_card_ge hle hRK).ge

end

section

theorem burnside_exists_complement {Y : Type*} [Group Y] [Finite Y] {p : ℕ}
    (hp : p.Prime) (Q : Sylow p Y)
    (hQ : Subgroup.normalizer ((Q : Subgroup Y) : Set Y) ≤
      Subgroup.centralizer ((Q : Subgroup Y) : Set Y)) :
    ∃ N : Subgroup Y, (∀ n ∈ N, Nat.Coprime p (orderOf n)) ∧
      (∀ y : Y, Nat.Coprime p (orderOf y) → y ∈ N) ∧
      (∀ y : Y, ∃ n ∈ N, ∃ d ∈ (Q : Subgroup Y), y = n * d) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(MonoidHom.transferSylow Q hQ).ker, ?_, ?_, ?_⟩
  · intro n hn
    have h1 : orderOf n ∣ Nat.card (MonoidHom.transferSylow Q hQ).ker := by
      have := orderOf_dvd_natCard (⟨n, hn⟩ : (MonoidHom.transferSylow Q hQ).ker)
      simpa using this
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (MonoidHom.not_dvd_card_ker_transferSylow Q hQ)).coprime_dvd_right h1
  · intro y hy
    rw [MonoidHom.mem_ker]
    obtain ⟨k, hk⟩ := Q.isPGroup (MonoidHom.transferSylow Q hQ y)
    have h2 : orderOf (MonoidHom.transferSylow Q hQ y) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
    have h3 : orderOf (MonoidHom.transferSylow Q hQ y) ∣ orderOf y := orderOf_map_dvd _ y
    have h4 : Nat.Coprime (p ^ k) (orderOf y) := Nat.Coprime.pow_left k hy
    have h5 : orderOf (MonoidHom.transferSylow Q hQ y) = 1 := Nat.eq_one_of_dvd_coprimes h4 h2 h3
    exact orderOf_eq_one_iff.mp h5
  · intro y
    have hcomp := MonoidHom.ker_transferSylow_isComplement' Q hQ
    obtain ⟨⟨a, d⟩, h, -⟩ := hcomp.existsUnique y
    exact ⟨a.1, a.2, d.1, d.2, h.symm⟩

theorem card_sylow_dvd {G : Type*} [Group G] [Finite G] {p N : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p * N) (hpN : ¬ p ∣ N) : Nat.card (Sylow p G) ∣ N := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hP : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.out.ne_zero
      (by rintro rfl; simp at hpN)]
    rw [add_apply, hp.out.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hpN, add_zero, pow_one]
  have hidx : P.index = N := by
    have := P.card_mul_index
    rw [hP, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  rw [← hidx]
  exact P.card_dvd_index

theorem chapter2_claim15_sylow_card_from_factorization
    {G : Type*} [Group G] [Finite G] (S : Sylow 3 G)
    (k u : ℕ) (hk : Nat.card G = 3 ^ k * u) (hu : ¬ 3 ∣ u) :
    Nat.card (S : Subgroup G) = 3 ^ k := by
  have hu0 : u ≠ 0 := by
    intro h
    subst u
    exact hu (dvd_zero 3)
  rw [Sylow.card_eq_multiplicity S, hk,
    Nat.factorization_mul (pow_ne_zero k (by norm_num)) hu0,
    add_apply, Nat.factorization_pow_self Nat.prime_three]
  have hufac : u.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hu
  rw [hufac]
  simp

theorem claim3_S_card_power_two
    {G : Type*} [Group G] [Finite G]
    (Q S : Subgroup G)
    (hsyl : ∃ P2 : Sylow 2 Q, S = (P2 : Subgroup Q).map Q.subtype) :
    ∃ n : ℕ, Nat.card S = 2 ^ n := by
  obtain ⟨P2, rfl⟩ := hsyl
  refine ⟨(Nat.card Q).factorization 2, ?_⟩
  calc
    Nat.card ((P2 : Subgroup Q).map Q.subtype) = Nat.card (P2 : Subgroup Q) :=
      Subgroup.card_map_of_injective (K := (P2 : Subgroup Q))
        (f := Q.subtype) Q.subtype_injective
    _ = 2 ^ (Nat.card Q).factorization 2 := Sylow.card_eq_multiplicity P2

theorem comm_of_isPGroup_of_cyclic_sylow {H : Type} [Group H] [Finite H]
    (hS : ∀ P : Sylow 3 H, IsCyclic ↥(P : Subgroup H)) {R : Subgroup H} (hR : IsPGroup 3 R)
    {r s : H} (hr : r ∈ R) (hs : s ∈ R) : r * s = s * r := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P, hRP⟩ := hR.exists_le_sylow
  have := hS P
  exact congrArg Subtype.val
    ((inferInstance : IsMulCommutative ↥(P : Subgroup H)).is_comm.comm ⟨r, hRP hr⟩ ⟨s, hRP hs⟩)

open Subgroup in
theorem eq_one_of_mem_center_of_perfect {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : commutator G = ⊤) (S : Sylow p G)
    (hSab : IsMulCommutative (S : Subgroup G)) {z : G} (hz : z ∈ center G)
    (hzS : z ∈ (S : Subgroup G)) : z = 1 := by
  let _ : CommGroup (S : Subgroup G) :=
    { (inferInstance : Group (S : Subgroup G)) with mul_comm := fun a b => hSab.is_comm.comm a b }
  have hτ := MonoidHom.transfer_eq_pow (MonoidHom.id (S : Subgroup G)) z fun k g₀ _ => by
    have hc := Subgroup.mem_center_iff.mp (pow_mem hz k) g₀
    rw [mul_assoc, ← hc, inv_mul_cancel_left]
  have hker : z ∈ (MonoidHom.transfer (MonoidHom.id (S : Subgroup G))).ker :=
    Group.Abelianization.commutator_le_ker _ (hG ▸ Subgroup.mem_top z)
  rw [MonoidHom.mem_ker, hτ] at hker
  have h1 : z ^ (S : Subgroup G).index = 1 := congrArg Subtype.val hker
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
  have h2 : z ^ p ^ n = 1 := by
    have := pow_card_eq_one' (x := (⟨z, hzS⟩ : (S : Subgroup G)))
    rw [hn] at this
    exact congrArg Subtype.val this
  have hcop : Nat.Coprime (p ^ n) (S : Subgroup G).index :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr S.not_dvd_index)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h2)
    (orderOf_dvd_of_pow_eq_one h1))

theorem eq_top_of_exists_sylow_le {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hSyl : ∀ p : ℕ, p ∈ (Nat.card G).primeFactors → ∀ [Fact p.Prime],
      ∃ P : Sylow p G, (P : Subgroup G) ≤ H) :
    H = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top]
  apply Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne'
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∈ (Nat.card G).primeFactors
    · obtain ⟨P, hPle⟩ := hSyl p hd
      refine le_antisymm
        (Nat.factorization_le_factorization_of_dvd_right
          (Subgroup.card_subgroup_dvd_card H) Nat.card_pos.ne' Nat.card_pos.ne') ?_
      rw [← pow_le_pow_iff_right₀ (Nat.Prime.one_lt hp), ← Sylow.card_eq_multiplicity P]
      have hc : Nat.card P = Nat.card (P.subgroupOf H) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPle).symm
      have hpP : IsPGroup p (P.subgroupOf H) := by
        refine IsPGroup.of_card (n := (Nat.card G).factorization p) ?_
        rw [← hc, ← Sylow.card_eq_multiplicity P]
      rcases IsPGroup.exists_le_sylow hpP with ⟨P', hP'⟩
      rw [← Sylow.card_eq_multiplicity P', hc]
      exact Subgroup.card_le_of_le hP'
    · have hnpG : ¬ p ∣ Nat.card G := by
        intro hpG
        exact hd ((Nat.mem_primeFactors).2 ⟨hp, hpG, Nat.card_pos.ne'⟩)
      have hnpH : ¬ p ∣ Nat.card H := by
        intro hpH
        exact hnpG (dvd_trans hpH (Subgroup.card_subgroup_dvd_card H))
      simp [Nat.factorization_eq_zero_of_not_dvd hnpG, Nat.factorization_eq_zero_of_not_dvd hnpH]
  · simp [Nat.factorization_eq_zero_of_not_prime (n := Nat.card G) (p := p) hp,
      Nat.factorization_eq_zero_of_not_prime (n := Nat.card H) (p := p) hp]

theorem eq_top_of_one_Sylow_per_prime {X : Type*} [Group X] [Finite X] (B : Subgroup X)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card X → ∃ Q : Sylow ℓ X, (Q : Subgroup X) ≤ B) :
    B = ⊤ := by
  by_contra hne
  have hidx : B.index ≠ 1 := fun h1 => hne (Subgroup.index_eq_one.mp h1)
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hidx
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓX : ℓ ∣ Nat.card X := hdvd.trans B.index_dvd_card
  obtain ⟨Q, hQB⟩ := h ℓ hℓ hℓX
  exact Q.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le hQB))

theorem even_card_of_noncyclic_sylow {G : Type u} [Group G] [Finite G]
    (hnc : ∀ U : Sylow 2 G, ¬ IsCyclic U) : Even (Nat.card G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice Sylow.nonempty
  rcases P.isPGroup.card_eq_or_dvd with hone | htwo
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hone).1
    exact (hnc P (inferInstance : IsCyclic P)).elim
  · exact even_iff_two_dvd.mpr (htwo.trans (Subgroup.card_subgroup_dvd_card P.toSubgroup))

theorem exists_equiv_map_eq {L G : Type*} [Group L] [Finite L] [Group G] {p : ℕ} [Fact p.Prime]
    (e : L ≃* G) (U : Sylow p L) (P : Sylow p G) :
    ∃ e' : L ≃* G, (U : Subgroup L).map e'.toMonoidHom = P := by
  have : Finite G := Finite.of_equiv L e.toEquiv
  set U' := U.mapSurjective (f := (e : L →* G)) e.surjective with hU'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G U' P
  refine ⟨e.trans (MulAut.conj g), ?_⟩
  have h2 : ((g • U' : Sylow p G) : Subgroup G) =
      (U' : Subgroup G).map (MulAut.conj g).toMonoidHom := by
    rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
    rfl
  rw [hg, hU', Sylow.coe_mapSurjective, Subgroup.map_map] at h2
  exact h2.symm

theorem exists_invariant {actor group : Type*}
    [Group actor] [Group group] [Finite group]
    (acting_prime sylow_prime : ℕ) [Fact (Nat.Prime acting_prime)]
    [Fact (Nat.Prime sylow_prime)] (prime_actor : IsPGroup acting_prime actor)
    (coprime : ¬ acting_prime ∣ Nat.card group) (homomorphism : actor →* MulAut group) :
    ∃ sylow : Sylow sylow_prime group, ∀ element : actor,
      (sylow : Subgroup group).map (homomorphism element).toMonoidHom = sylow := by
  let := MulDistribMulAction.compHom group homomorphism
  obtain ⟨sample⟩ := Sylow.nonempty (p := sylow_prime) (G := group)
  have not_divides : ¬ acting_prime ∣ Nat.card (Sylow sylow_prime group) := by
    intro divides
    exact coprime (divides.trans (sample.card_dvd_index.trans
      (sample : Subgroup group).index_dvd_card))
  obtain ⟨sylow, fixed⟩ := prime_actor.nonempty_fixed_point_of_prime_not_dvd_card
    (Sylow sylow_prime group) not_divides
  refine ⟨sylow, ?_⟩
  intro element
  have fixed_subgroup := congrArg (fun current : Sylow sylow_prime group =>
    (current : Subgroup group)) (MulAction.mem_fixedPoints.mp fixed element)
  rw [Sylow.pointwise_smul_def] at fixed_subgroup
  exact fixed_subgroup

theorem exists_noncomm_of_sylow_lift {M C : Type*} [Group M] [Finite M] [Group C]
    (f : M →* C) (hker : ∀ z : M, f z = 1 → ∀ k : ℕ, z ^ 3 ^ k = 1 → z = 1) (S : Sylow 3 M)
    {Q : Subgroup C} (hQ : IsPGroup 3 Q) (hQf : Q ≤ f.range) {x y : C} (hxQ : x ∈ Q)
    (hyQ : y ∈ Q) (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hxy : x * y ≠ y * x) :
    ∃ u ∈ (S : Subgroup M), ∃ v ∈ (S : Subgroup M), u ^ 3 = 1 ∧ v ^ 3 = 1 ∧ u * v ≠ v * u := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set g : M →* f.range := f.rangeRestrict with hg
  have hgs : Function.Surjective g := f.rangeRestrict_surjective
  have : Finite f.range := Finite.of_surjective g hgs
  let T₀ : Sylow 3 f.range := S.mapSurjective hgs
  have hQ' : IsPGroup 3 (Q.subgroupOf f.range) := hQ.comap_subtype
  obtain ⟨T, hQT⟩ := hQ'.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq f.range T₀ T
  have hconj : ∀ q ∈ Q.subgroupOf f.range, ∃ u ∈ (S : Subgroup M), g u = h⁻¹ * q * h := by
    intro q hq
    have hqT : q ∈ ((h • T₀ : Sylow 3 f.range) : Subgroup f.range) := hh ▸ hQT hq
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hqT
    obtain ⟨t, ht, rfl⟩ := hqT
    have ht' : t ∈ (S : Subgroup M).map g := ht
    obtain ⟨u, hu, hut⟩ := Subgroup.mem_map.mp ht'
    refine ⟨u, hu, ?_⟩
    rw [hut]
    simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]
  have hcube : ∀ z : f.range, z ^ 3 = 1 → (h⁻¹ * z * h) ^ 3 = 1 := by
    intro z hz
    rw [show h⁻¹ * z * h = h⁻¹ * z * h⁻¹⁻¹ by rw [inv_inv], conj_pow, hz, mul_one, mul_inv_cancel]
  have hlift : ∀ (z : C) (hz : z ∈ Q), z ^ 3 = 1 → ∃ u ∈ (S : Subgroup M), u ^ 3 = 1 ∧
      g u = h⁻¹ * (⟨z, hQf hz⟩ : f.range) * h := by
    intro z hz hz3
    obtain ⟨u, hu, hgu⟩ := hconj ⟨z, hQf hz⟩ hz
    refine ⟨u, hu, ?_, hgu⟩
    have hz3' : (⟨z, hQf hz⟩ : f.range) ^ 3 = 1 := Subtype.ext (by simpa using hz3)
    have h1 : f (u ^ 3) = 1 := by
      have hg3 : g (u ^ 3) = 1 := by rw [map_pow, hgu]; exact hcube _ hz3'
      exact congrArg Subtype.val hg3
    obtain ⟨k, hk⟩ := S.isPGroup ⟨u, hu⟩
    refine hker (u ^ 3) h1 k ?_
    rw [← pow_mul, mul_comm, pow_mul]
    have hk' : u ^ 3 ^ k = 1 := by simpa using congrArg Subtype.val hk
    rw [hk', one_pow]
  obtain ⟨u, hu, hu3, hgu⟩ := hlift x hxQ hx
  obtain ⟨v, hv, hv3, hgv⟩ := hlift y hyQ hy
  refine ⟨u, hu, v, hv, hu3, hv3, fun hcomm => hxy ?_⟩
  have h1 : g (u * v) = g (v * u) := by rw [hcomm]
  rw [map_mul, map_mul, hgu, hgv] at h1
  have h2 := congrArg (fun z => h * z * h⁻¹) h1
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h2
  exact congrArg Subtype.val h2

theorem exists_sylow_central_involution (X : Type) [Group X] [Finite X]
    (h2 : 2 ∣ Nat.card X) :
    ∃ (P : Sylow 2 X) (t : X), t ∈ (P : Subgroup X) ∧
      (∀ s ∈ (P : Subgroup X), s * t = t * s) ∧ orderOf t = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 X) := inferInstance
  have hfac : 0 < (Nat.card X).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two Nat.card_pos.ne' h2
  have hnt : Nontrivial (P : Subgroup X) := by
    rw [← Finite.one_lt_card_iff_nontrivial, Sylow.card_eq_multiplicity P]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Nat.card X).factorization 2 := Nat.pow_le_pow_right (by norm_num) hfac
  obtain ⟨c, hcZ, hc1⟩ : ∃ c ∈ Subgroup.center (P : Subgroup X), c ≠ 1 := by
    obtain ⟨c, hc, hcn⟩ := _root_.exists_mem_notMem_of_lt (IsPGroup.bot_lt_center (P.isPGroup))
    exact ⟨c, hc, fun h => hcn (by rw [Subgroup.mem_bot]; exact h)⟩
  have hdvd : 2 ∣ orderOf c := IsPGroup.dvd_orderOf (P.isPGroup) hc1
  have hZdvd : 2 ∣ Nat.card (Subgroup.center (P : Subgroup X)) := by
    have h1 : orderOf (⟨c, hcZ⟩ : Subgroup.center (P : Subgroup X)) = orderOf c :=
      (Subgroup.orderOf_coe ⟨c, hcZ⟩).symm
    exact dvd_trans hdvd (h1 ▸ orderOf_dvd_natCard _)
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 2 hZdvd
  refine ⟨P, (w : (P : Subgroup X)), w.1.2, ?_, ?_⟩
  · intro x hx
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 w.2 ⟨x, hx⟩)
  · exact (Subgroup.orderOf_coe w.1).trans ((Subgroup.orderOf_coe w).trans hw)

theorem exists_sylow_eq_zpowers {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hbound : ∀ P : Subgroup G, IsPGroup p P → Nat.card P ∣ p) {g : G} (hg : orderOf g = p) :
    ∃ S : Sylow p G, (S : Subgroup G) = Subgroup.zpowers g := by
  have hzp : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨S, hS⟩ := hzp.exists_le_sylow
  refine ⟨S, (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
  have h1 : Nat.card (S : Subgroup G) ≤ p :=
    Nat.le_of_dvd (Fact.out : p.Prime).pos (hbound _ S.isPGroup)
  rwa [Nat.card_zpowers, hg]

theorem exists_sylow_subgroupOf_eq {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
    (N : Subgroup H) [N.Normal] (P : Sylow p H) :
    ∃ Q : Sylow p N, (Q : Subgroup N) = (P : Subgroup H).subgroupOf N := by
  let intersection := (P : Subgroup H).subgroupOf N
  have hintersectionP : IsPGroup p intersection := P.isPGroup.comap_subtype
  obtain ⟨relative, hrelative⟩ := hintersectionP.exists_le_sylow
  let mapped := (relative : Subgroup N).map N.subtype
  have hmappedP : IsPGroup p mapped := relative.isPGroup.map N.subtype
  obtain ⟨overgroup, hovergroup⟩ := hmappedP.exists_le_sylow
  obtain ⟨actor, hactor⟩ := MulAction.exists_smul_eq H overgroup P
  have hconjugateSylow : (overgroup : Subgroup H).map (MulAut.conj actor).toMonoidHom =
      (P : Subgroup H) := by
    rw [← hactor, Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
    rfl
  let conjugated := mapped.map (MulAut.conj actor).toMonoidHom
  have hconjugatedSylow : conjugated ≤ (P : Subgroup H) := by
    rw [← hconjugateSylow]
    exact Subgroup.map_mono hovergroup
  have hconjugatedNormal : conjugated ≤ N := by
    intro element hmem
    obtain ⟨original, horiginal, rfl⟩ := Subgroup.mem_map.mp hmem
    obtain ⟨relativeElement, _, rfl⟩ := Subgroup.mem_map.mp horiginal
    exact (inferInstance : N.Normal).conj_mem relativeElement relativeElement.property actor
  have hle : conjugated ≤ (P : Subgroup H) ⊓ N := le_inf hconjugatedSylow hconjugatedNormal
  have hcardConjugated : Nat.card conjugated = Nat.card (relative : Subgroup N) := by
    rw [Subgroup.card_map_of_injective (MulAut.conj actor).injective,
      Subgroup.card_map_of_injective N.subtype_injective]
  have hcardIntersection : Nat.card ↥((P : Subgroup H) ⊓ N) = Nat.card intersection := by
    rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective N.subtype_injective]
  have hcardGe : Nat.card (relative : Subgroup N) ≤ Nat.card intersection := by
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hcardConjugated, hcardIntersection] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  exact ⟨relative, (Subgroup.eq_of_le_of_card_ge hrelative hcardGe).symm⟩

theorem finite_sylow_of_finite (p : ℕ) (G : Type*) [Group G] [Finite G] :
    Finite (Sylow p G) :=
  Finite.of_injective (fun P : Sylow p G => ((P : Subgroup G) : Set G))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

theorem image_on_sylow_of_pGroup {N : Type*} {A : Type*} [Group N] [Finite N] [Group A] {p : ℕ}
    [Fact p.Prime] (hA : IsPGroup p A) (φ : N →* A) (Q : Sylow p N) (m : N) :
    ∃ q : N, q ∈ (Q : Subgroup N) ∧ φ q = φ m := by
  let T : Sylow p φ.range := Q.mapSurjective φ.rangeRestrict_surjective
  have htop : (T : Subgroup φ.range) = ⊤ :=
    (T.maximal_isPGroup.eq_of_ge ((hA.to_subgroup φ.range).to_subgroup ⊤) le_top).symm
  have hm : (⟨φ m, ⟨m, rfl⟩⟩ : φ.range) ∈ (T : Subgroup φ.range) := by
    rw [htop]
    trivial
  change (⟨φ m, ⟨m, rfl⟩⟩ : φ.range) ∈ (Q : Subgroup N).map φ.rangeRestrict at hm
  obtain ⟨q, hq, heq⟩ := Subgroup.mem_map.mp hm
  exact ⟨q, hq, congrArg Subtype.val heq⟩

theorem inv_conj_mem {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) (k : G) {x : G}
    (hx : x ∈ ((k • P : Sylow p G) : Subgroup G)) : k⁻¹ * x * k ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [MulAut.smul_def, MulAut.conj_inv_apply] using hx

theorem isCyclic_of_isPGroup_of_injective {X Y : Type*} [Group X] [Group Y] [Finite Y]
    (hcyc : ∀ Q : Sylow 2 Y, IsCyclic Q) {f : X →* Y} (hf : Function.Injective f)
    (hX : IsPGroup 2 X) : IsCyclic X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := (hX.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  have := hcyc Q
  exact isCyclic_of_injective ((Subgroup.inclusion hQ).comp (MonoidHom.ofInjective hf).toMonoidHom)
    ((Subgroup.inclusion_injective hQ).comp (MonoidHom.ofInjective hf).injective)

theorem max65_card_le_sylow {H : Type} [Group H] [Finite H] {Q : Subgroup H}
    (hQ : IsPGroup 3 Q) (R : Sylow 3 H) : Nat.card Q ≤ Nat.card R := by
  obtain ⟨R₂, hR₂⟩ := hQ.exists_le_sylow
  rw [R.card_eq_multiplicity, ← R₂.card_eq_multiplicity]
  exact Subgroup.card_le_of_le hR₂

theorem mem_sylow_smul {G : Type*} [Group G] {p : ℕ} {P : Sylow p G} {g x : G} :
    x ∈ (g • P : Sylow p G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  show x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ _
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]

theorem mem_zpowers_of_cyclic_sylow {H : Type} [Group H] [Finite H]
    (hS : ∀ P : Sylow 3 H, IsCyclic ↥(P : Subgroup H)) {u v : H} (hu3 : u ^ 3 = 1)
    (hu1 : u ≠ 1) (hv3 : v ^ 3 = 1) (hv1 : v ≠ 1) (huv : Commute u v) :
    u ∈ Subgroup.zpowers v := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hou : orderOf u = 3 := orderOf_eq_prime hu3 hu1
  have hov : orderOf v = 3 := orderOf_eq_prime hv3 hv1
  have hzu : IsPGroup 3 (Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hou, pow_one])
  have hzv : IsPGroup 3 (Subgroup.zpowers v) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hov, pow_one])
  have hle : Subgroup.zpowers u ≤
      Subgroup.normalizer ((Subgroup.zpowers v : Subgroup H) : Set H) := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.centralizer_le_normalizer _ ?_
    rw [Subgroup.mem_centralizer_iff]
    rintro h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact huv.symm.zpow_left k
  obtain ⟨P, hP⟩ := (IsPGroup.to_sup_of_normal_right' hzu hzv hle).exists_le_sylow
  have := hS P
  have hmu : u ∈ (P : Subgroup H) := hP (Subgroup.mem_sup_left (Subgroup.mem_zpowers u))
  have hmv : v ∈ (P : Subgroup H) := hP (Subgroup.mem_sup_right (Subgroup.mem_zpowers v))
  have hu' : orderOf (⟨u, hmu⟩ : (P : Subgroup H)) = 3 := by
    rw [Subgroup.orderOf_mk, hou]
  have hv' : orderOf (⟨v, hmv⟩ : (P : Subgroup H)) = 3 := by
    rw [Subgroup.orderOf_mk, hov]
  have heq : Subgroup.zpowers (⟨u, hmu⟩ : (P : Subgroup H)) =
      Subgroup.zpowers (⟨v, hmv⟩ : (P : Subgroup H)) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hu', hv'])
  have hmem : (⟨u, hmu⟩ : (P : Subgroup H)) ∈
      Subgroup.zpowers (⟨v, hmv⟩ : (P : Subgroup H)) := by
    rw [← heq]
    exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

theorem natCard_sylow_of_natCard_eq_24 {Y : Type*} [Group Y] [Finite Y]
    (h : Nat.card Y = 24) (P : Sylow 2 Y) : Nat.card (P : Subgroup Y) = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
  have hidx := Subgroup.card_mul_index (P : Subgroup Y)
  have hodd : ¬ 2 ∣ (P : Subgroup Y).index := P.not_dvd_index
  rw [ha, h] at hidx
  have ha4 : a < 5 := by
    by_contra hcon
    push Not at hcon
    have : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hcon
    have : 0 < (P : Subgroup Y).index := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hidx)
    nlinarith
  rw [ha]
  interval_cases a <;> simp at hidx ⊢ <;> omega

theorem normal_subgroup_sup_sylow_eq_top_of_pGroup_quotient {X : Type*} [Group X] [Finite X] (prime : ℕ)
    (hprime : prime.Prime) (normalGroup : Subgroup X) (hnormal : normalGroup.Normal)
    (hquotient : IsPGroup prime (X ⧸ normalGroup)) (sylowGroup : Sylow prime X) :
    (sylowGroup : Subgroup X) ⊔ normalGroup = ⊤ := by
  let : Fact prime.Prime := ⟨hprime⟩
  let : normalGroup.Normal := hnormal
  let quotientSylow := sylowGroup.mapSurjective (QuotientGroup.mk'_surjective normalGroup)
  have hquotientTop : (quotientSylow : Subgroup (X ⧸ normalGroup)) = ⊤ := by
    exact (quotientSylow.maximal_isPGroup.eq_of_ge (hquotient.to_subgroup ⊤) le_top).symm
  have hmap : (sylowGroup : Subgroup X).map (QuotientGroup.mk' normalGroup) = ⊤ := by
    rw [← Sylow.coe_mapSurjective]
    exact hquotientTop
  have hcomap := congrArg (fun subgroup : Subgroup (X ⧸ normalGroup) =>
    subgroup.comap (QuotientGroup.mk' normalGroup)) hmap
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap

/-- If a Sylow subgroup maps into a quotient of order coprime to its prime,
then it lies in the quotient kernel. -/
theorem section10_sylow_le_of_quotient_coprime
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hcop : Nat.Coprime p (Nat.card (G ⧸ N))) :
    (P : Subgroup G) ≤ N := by
  classical
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let Pbar : Subgroup (G ⧸ N) := (P : Subgroup G).map q
  have hPbarp : IsPGroup p Pbar := P.isPGroup.map q
  have hPbarcop : Nat.Coprime p (Nat.card Pbar) :=
    Nat.Coprime.of_dvd_right (Subgroup.card_subgroup_dvd_card Pbar) hcop
  have hPbarCard : Nat.card Pbar = 1 := by
    rcases hPbarp.card_eq_or_dvd with hcard | hdiv
    · exact hcard
    · exact False.elim
        (((Fact.out : Nat.Prime p).coprime_iff_not_dvd).1 hPbarcop hdiv)
  have hPbarBot : Pbar = ⊥ := Subgroup.card_eq_one.mp hPbarCard
  intro x hx
  have hxbar : q x ∈ Pbar := Subgroup.mem_map_of_mem q hx
  have hxone : q x = 1 := by
    simpa [hPbarBot] using hxbar
  exact (QuotientGroup.eq_one_iff (N := N) (x := x)).1 hxone

/-- If a subgroup `H` contains a Sylow 3-subgroup `P`, then the number of
Sylow 3-subgroups of `H` is the relative index `[N_G(P) : N_G(P) ∩ H]`. -/
lemma sylow3_count_eq_relIndex
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G)
    (P : Sylow 3 G) (hPleH : (P : Subgroup G) ≤ H) :
    Nat.card (Sylow 3 (↥H)) =
      (Subgroup.normalizer (((P : Subgroup G) : Set G))).relIndex H := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 (↥H) := P.subtype hPleH
  have hQ : (Q : Subgroup (↥H)) = (P : Subgroup G).subgroupOf H := by
    exact Sylow.coe_subtype P hPleH
  have hQset : (Q : Set (↥H)) = (((P : Subgroup G).subgroupOf H) : Set (↥H)) := by
    exact congrArg (fun S : Subgroup (↥H) => (S : Set (↥H))) hQ
  have hnorm : Subgroup.normalizer (Q : Set (↥H)) =
      (Subgroup.normalizer (((P : Subgroup G) : Set G))).subgroupOf H := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    rw [hQset]
    rw [Subgroup.mem_normalizer_iff]
    have hmemP : (x : G) ∈ Subgroup.normalizer (((P : Subgroup G) : Set G)) ↔
        ∀ g : G, g ∈ (P : Subgroup G) ↔ (x : G) * g * (x : G)⁻¹ ∈ (P : Subgroup G) :=
      Subgroup.mem_normalizer_iff
    rw [hmemP]
    constructor
    · intro hx g
      constructor
      · intro hgP
        have hx' := hx (⟨g, hPleH hgP⟩ : ↥H)
        have hleft : (⟨g, hPleH hgP⟩ : ↥H) ∈ (P : Subgroup G).subgroupOf H := by
          rw [Subgroup.mem_subgroupOf]
          exact hgP
        have hz : x * (⟨g, hPleH hgP⟩ : ↥H) * x⁻¹ ∈ (P : Subgroup G).subgroupOf H :=
          hx'.mp hleft
        rw [Subgroup.mem_subgroupOf] at hz
        change (x : G) * g * (x : G)⁻¹ ∈ P
        exact hz
      · intro hg'
        have hgH : g ∈ H := by
          have hxmem : (x : G) ∈ H := x.2
          have hxg : (x : G) * g * (x : G)⁻¹ ∈ H := hPleH hg'
          have hg_eq : g = (x : G)⁻¹ * ((x : G) * g * (x : G)⁻¹) * (x : G) := by
            group
          rw [hg_eq]
          exact H.mul_mem (H.mul_mem (H.inv_mem hxmem) hxg) x.2
        have hx' := hx (⟨g, hgH⟩ : ↥H)
        have hright : x * (⟨g, hgH⟩ : ↥H) * x⁻¹ ∈ (P : Subgroup G).subgroupOf H := by
          rw [Subgroup.mem_subgroupOf]
          change (x : G) * g * (x : G)⁻¹ ∈ P
          exact hg'
        have hz : (⟨g, hgH⟩ : ↥H) ∈ (P : Subgroup G).subgroupOf H := hx'.mpr hright
        rw [Subgroup.mem_subgroupOf] at hz
        exact hz
    · intro hxR h
      constructor
      · intro hh
        rw [Subgroup.mem_subgroupOf] at hh ⊢
        simpa using ((hxR (h : G)).mp hh)
      · intro hh
        rw [Subgroup.mem_subgroupOf] at hh ⊢
        simpa using ((hxR (h : G)).mpr hh)
  have hcard := Q.card_eq_index_normalizer
  rw [hnorm] at hcard
  change Nat.card (Sylow 3 (↥H)) =
    (Subgroup.normalizer (((P : Subgroup G) : Set G))).relIndex H
  exact hcard

theorem sylow_card_perm_five (P : Sylow 2 (Equiv.Perm (Fin 5))) : Nat.card P = 8 := by
  rw [Sylow.card_eq_multiplicity, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 5)),
    Fintype.card_perm]
  have h120 : (Nat.factorial (Fintype.card (Fin 5))) = 2 ^ 3 * 15 := by
    rw [Fintype.card_fin]; decide
  rw [h120, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp only [add_apply, Nat.Prime.factorization_pow Nat.prime_two]
  have h15 : (15 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp [h15]

open scoped Pointwise in
/-- Huppert I.7.5, conjugacy of Sylow subgroups. -/
theorem sylow_eq_map_conj
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) :
    ∃ g : G, (Q : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g, ?_⟩
  calc
    (Q : Subgroup G) = (g • P : Sylow p G) := congrArg Sylow.toSubgroup hg.symm
    _ = MulAut.conj g • (P : Subgroup G) := Sylow.coe_subgroup_smul
    _ = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := rfl

theorem sylow_extension_of_normalizer_le
    {ambient : Type u} [Group ambient] [Finite ambient]
    (prime : ℕ) [Fact prime.Prime] (localGroup : Subgroup ambient)
    (localSylow : Sylow prime localGroup)
    (hnormalizer : Subgroup.normalizer
      ((localSylow : Subgroup localGroup).map localGroup.subtype : Set ambient) ≤ localGroup) :
    ∃ ambientSylow : Sylow prime ambient,
      (ambientSylow : Subgroup ambient) = (localSylow : Subgroup localGroup).map localGroup.subtype := by
  let mapped := (localSylow : Subgroup localGroup).map localGroup.subtype
  obtain ⟨ambientSylow, hcontained⟩ := (localSylow.isPGroup.map localGroup.subtype).exists_le_sylow
  let subgroup := mapped.subgroupOf (ambientSylow : Subgroup ambient)
  let : Group.IsNilpotent (ambientSylow : Subgroup ambient) := ambientSylow.isPGroup.isNilpotent
  have hnormalizerInside : Subgroup.normalizer (subgroup : Set (ambientSylow : Subgroup ambient)) = subgroup := by
    apply le_antisymm _ Subgroup.le_normalizer
    rw [← Subgroup.subgroupOf_normalizer_eq hcontained]
    intro member hmember
    have hmemberLocal : (member : ambient) ∈ localGroup := hnormalizer hmember
    have hlocalIntersectionGroup : IsPGroup prime
        ((ambientSylow : Subgroup ambient).subgroupOf localGroup) := ambientSylow.isPGroup.comap_subtype
    have hlocalContains : (localSylow : Subgroup localGroup) ≤
        (ambientSylow : Subgroup ambient).subgroupOf localGroup := by
      intro scalar hscalar
      exact hcontained (Subgroup.mem_map_of_mem localGroup.subtype hscalar)
    have hlocalEqual := localSylow.maximal_isPGroup.eq_of_le hlocalIntersectionGroup hlocalContains
    have hmemberSylow : (⟨(member : ambient), hmemberLocal⟩ : localGroup) ∈
        (localSylow : Subgroup localGroup) := hlocalEqual ▸ member.property
    exact Subgroup.mem_map_of_mem localGroup.subtype hmemberSylow
  have htop := (normalizerCondition_iff_only_full_group_self_normalizing.mp
    (Group.normalizerCondition_of_isNilpotent (G := (ambientSylow : Subgroup ambient))))
      subgroup hnormalizerInside
  have hequal : mapped = (ambientSylow : Subgroup ambient) :=
    le_antisymm hcontained (Subgroup.subgroupOf_eq_top.mp htop)
  exact ⟨ambientSylow, hequal.symm⟩

theorem sylow_isCyclic_of_surjective {G H : Type*} [Group G] [Group H] [Finite G] {p : ℕ}
    [Fact p.Prime] {f : G →* H} (hf : Function.Surjective f) (hG : ∀ S : Sylow p G, IsCyclic S)
    (Q : Sylow p H) : IsCyclic Q := by
  obtain ⟨S, rfl⟩ := Sylow.mapSurjective_surjective hf p Q
  have := hG S
  rw [Sylow.coe_mapSurjective]
  exact isCyclic_of_surjective _ (MonoidHom.subgroupMap_surjective _ _)

/-- If `N ⊴ G` and `S ∈ Syl_p G`, then `S ∩ N` (viewed as a subgroup of `N`) is a Sylow
`p`-subgroup of `N`: it is a `p`-group (as a subgroup of `S`), and it is maximal among
the `p`-subgroups of `N` because every `p`-subgroup `Q` of `N` is conjugate in `G` to a
subgroup of `S`, hence (conjugating back into the normal subgroup `N`) to a subgroup of
`S ∩ N`, so `|Q| ≤ |S ∩ N|`.  (Standard "Sylow ∩ normal = Sylow of normal".) -/
lemma sylow_subgroupOf_normal {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (S : Sylow p G) (N : Subgroup G) [N.Normal] :
    ∃ P : Sylow p (↥N), (P : Subgroup (↥N)).map N.subtype = (S : Subgroup G) ⊓ N := by
  classical
  let T : Subgroup (↥N) := (S : Subgroup G).subgroupOf N
  have hT_map : T.map N.subtype = (S : Subgroup G) ⊓ N := by
    simp [T, Subgroup.subgroupOf_map_subtype]
  have hT_p : IsPGroup p T := by
    intro x
    let xs : ↥(S : Subgroup G) := ⟨x.1.1, x.2⟩
    rcases (S.isPGroup xs) with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa [Subgroup.coe_pow] using congrArg Subtype.val hn
  have hT_max : ∀ {Q : Subgroup (↥N)}, IsPGroup p Q → T ≤ Q → Q = T := by
    intro Q hQ hTQ
    let QG : Subgroup G := Q.map N.subtype
    have hQG_p : IsPGroup p QG := IsPGroup.map hQ N.subtype
    obtain ⟨T', hQ_le_T'⟩ := IsPGroup.exists_le_sylow hQG_p
    obtain ⟨x, hx⟩ : ∃ x : G, x • S = T' := MulAction.exists_smul_eq G S T'
    have hQG_le_xS : QG ≤ ((x • S : Sylow p G) : Subgroup G) := by
      simpa [hx] using hQ_le_T'
    have hQGx_le_S : QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom ≤ (S : Subgroup G) := by
      calc
        QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom
            ≤ ((x • S : Sylow p G) : Subgroup G).map (MulAut.conj (x⁻¹ : G)).toMonoidHom :=
              Subgroup.map_mono hQG_le_xS
        _ = (S : Subgroup G) := by
          have hxS_eq : ((x • S : Sylow p G) : Subgroup G) =
              (S : Subgroup G).map (MulAut.conj (x : G)).toMonoidHom := by
            rfl
          rw [hxS_eq]
          calc
            ((S : Subgroup G).map (MulAut.conj (x : G)).toMonoidHom).map
                (MulAut.conj (x⁻¹ : G)).toMonoidHom
                = (S : Subgroup G).map
                    ((MulAut.conj (x⁻¹ : G)).toMonoidHom.comp (MulAut.conj (x : G)).toMonoidHom) := by
                      rw [Subgroup.map_map]
            _ = (S : Subgroup G) := by
              ext g
              simp [MulAut.conj_apply, mul_assoc]
    have hQGx_le_N : QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom ≤ N := by
      have hNinv : N.map (MulAut.conj (x⁻¹ : G)).toMonoidHom = N := by
        have hxN : x⁻¹ ∈ Subgroup.normalizer (N : Set G) :=
          (Subgroup.normalizer_eq_top_iff.mpr (inferInstance : N.Normal)) ▸ trivial
        exact (Subgroup.mem_normalizer_iff_map_conj_eq).1 hxN
      calc
        QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom
            ≤ N.map (MulAut.conj (x⁻¹ : G)).toMonoidHom := by
              exact Subgroup.map_mono (by
                intro y hy
                rcases Subgroup.mem_map.mp hy with ⟨n, hn, rfl⟩
                exact n.2)
        _ = N := hNinv
    have hQGx_le_T : QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom ≤ T.map N.subtype := by
      rw [hT_map]
      exact le_inf hQGx_le_S hQGx_le_N
    have hcard_Q_le_T : Nat.card Q ≤ Nat.card T := by
      calc
        Nat.card Q = Nat.card QG := by
          symm
          exact Subgroup.card_map_of_injective (K := Q) (f := N.subtype) N.subtype_injective
        _ = Nat.card (QG.map (MulAut.conj (x⁻¹ : G)).toMonoidHom) := by
          symm
          exact Subgroup.card_map_of_injective (K := QG) (f := (MulAut.conj (x⁻¹ : G)).toMonoidHom)
            (MulAut.conj (x⁻¹ : G)).injective
        _ ≤ Nat.card (T.map N.subtype) := Subgroup.card_le_of_le hQGx_le_T
        _ = Nat.card T := by
          exact Subgroup.card_map_of_injective (K := T) (f := N.subtype) N.subtype_injective
    have hTQ_map_le : T.map N.subtype ≤ QG := Subgroup.map_mono hTQ
    have hcard_QT : Nat.card QG ≤ Nat.card (T.map N.subtype) := by
      calc
        Nat.card QG = Nat.card Q := by
          exact Subgroup.card_map_of_injective (K := Q) (f := N.subtype) N.subtype_injective
        _ ≤ Nat.card T := hcard_Q_le_T
        _ = Nat.card (T.map N.subtype) := by
          symm
          exact Subgroup.card_map_of_injective (K := T) (f := N.subtype) N.subtype_injective
    have hTQ_map_eq : T.map N.subtype = QG := Subgroup.eq_of_le_of_card_ge hTQ_map_le hcard_QT
    apply (Subgroup.map_injective (f := N.subtype) N.subtype_injective)
    simpa [QG] using hTQ_map_eq.symm
  refine ⟨⟨T, hT_p, fun {Q} hQ hTQ => (hT_max hQ hTQ).le⟩, hT_map⟩

section

open Subgroup
variable {G : Type} [Group G]

theorem isCyclic_sylow_of_le [Finite G] {D C : Subgroup G} (hDC : D ≤ C)
    (hC : ∀ P : Sylow 2 ↥C, IsCyclic (P : Subgroup ↥C)) :
    ∀ P : Sylow 2 ↥D, IsCyclic (P : Subgroup ↥D) := by
  intro P
  have hinj : Function.Injective (Subgroup.inclusion hDC) := Subgroup.inclusion_injective hDC
  obtain ⟨Q, hle⟩ := (P.isPGroup.map (Subgroup.inclusion hDC)).exists_le_sylow
  have : IsCyclic ↥(Q : Subgroup ↥C) := hC Q
  have hcyc' : IsCyclic ↥((P : Subgroup ↥D).map (Subgroup.inclusion hDC)) :=
    Subgroup.isCyclic_of_le hle
  exact isCyclic_of_surjective
    (Subgroup.equivMapOfInjective (P : Subgroup ↥D) (Subgroup.inclusion hDC) hinj).symm
    (MulEquiv.surjective _)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem s208k_coe_smul_sylow (g : G) (P : Sylow 2 G) :
    ((g • P : Sylow 2 G) : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
  rfl

end

section

open Subgroup
variable {X : Type} [Group X]

theorem exists_map_conj_le_join [Finite X] {E : Subgroup X} (hE : IsPGroup 2 E)
    (S : Sylow 2 X) : ∃ g : X, E.map (MulAut.conj g).toMonoidHom ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P S
  have h : ((g • P : Sylow 2 X) : Subgroup X) =
      (P : Subgroup X).map (MulAut.conj g).toMonoidHom := rfl
  exact ⟨g, by rw [← hg, h]; exact Subgroup.map_mono hP⟩

end

section

open Subgroup
variable {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [hp : Fact p.Prime]

end

section

open Subgroup
variable {p : ℕ} {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem case2ab_pow_pow_eq_one_of_mem_sylow (S : Sylow p Y) {a : Y} (ha : a ∈ (S : Subgroup Y)) :
    ∃ k : ℕ, a ^ (p ^ k) = 1 := by
  obtain ⟨k, hk⟩ := S.isPGroup ⟨a, ha⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end

section

open scoped MatrixGroups
open Subgroup
variable {K : Type} [Group K] [Finite K]

end

section

open scoped MatrixGroups
variable {X : Type} [Group X] [Finite X]

theorem sylow_le_of_index {K : Subgroup X} [K.Normal] (P : Sylow 3 X) (hidx : ¬ 3 ∣ K.index) :
    (P : Subgroup X) ≤ K := by
  have hp : IsPGroup 3 ((P : Subgroup X).map (QuotientGroup.mk' K)) :=
    P.isPGroup.map (QuotientGroup.mk' K)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hp
  have hdvd : Nat.card ((P : Subgroup X).map (QuotientGroup.mk' K)) ∣ K.index :=
    Subgroup.card_subgroup_dvd_card _
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra h
    exact hidx ((dvd_pow_self 3 h).trans hdvd)
  rw [hk0, pow_zero] at hk
  have hbot := Subgroup.card_eq_one.1 hk
  intro x hx
  have : QuotientGroup.mk' K x ∈ ((P : Subgroup X).map (QuotientGroup.mk' K)) :=
    Subgroup.mem_map_of_mem _ hx
  rw [hbot, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff x).1 this

end

section

open scoped MatrixGroups Pointwise
variable {G : Type*} [Group G]

theorem sylow_finite [Finite G] : Finite (Sylow 2 G) :=
  Finite.of_injective (fun P : Sylow 2 G => (P : Set G)) SetLike.coe_injective

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem le_sup_normalizer_of_sylow_le {p : ℕ} [Fact p.Prime] {D M : Subgroup G}
    (S : Sylow p G) (hSD : (S : Subgroup G) ≤ D) (hDM : D ≤ M) (hDn : (D.subgroupOf M).Normal) :
    M ≤ D ⊔ normalizer ((S : Subgroup G) : Set G) := by
  intro m hm
  have hSM : (S : Subgroup G) ≤ M := hSD.trans hDM
  let P : Sylow p ↥M := S.subtype hSM
  have hPD : (P : Subgroup ↥M) ≤ D.subgroupOf M := by
    rw [Sylow.coe_subtype]
    intro x hx
    exact mem_subgroupOf.2 (hSD (mem_subgroupOf.1 hx))
  have := hDn
  have hF := Sylow.normalizer_sup_eq_top' P hPD
  have hmem : (⟨m, hm⟩ : ↥M) ∈ normalizer ((P : Subgroup ↥M) : Set ↥M) ⊔ D.subgroupOf M :=
    hF ▸ mem_top _
  have hmap := mem_map_of_mem M.subtype hmem
  rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hDM] at hmap
  refine (sup_le ?_ le_sup_left : _ ≤ D ⊔ _) hmap
  rintro _ ⟨n, hn, rfl⟩
  refine le_sup_right (a := D) ?_
  rw [SetLike.mem_coe, mem_normalizer_iff] at hn
  rw [mem_normalizer_iff]
  intro s
  constructor
  · intro hs
    have h1 := (hn ⟨s, hSM hs⟩).1 (by rw [Sylow.coe_subtype]; exact mem_subgroupOf.2 hs)
    rw [Sylow.coe_subtype, mem_subgroupOf] at h1
    simpa using h1
  · intro hs
    have hsM : s ∈ M := by
      have h1 := M.mul_mem (M.mul_mem (M.inv_mem n.2) (hSM hs)) n.2
      simpa [mul_assoc] using h1
    have h1 := (hn ⟨s, hsM⟩).2 (by
      rw [Sylow.coe_subtype, mem_subgroupOf]
      simpa using hs)
    rw [Sylow.coe_subtype, mem_subgroupOf] at h1
    simpa using h1

end

section

open scoped Pointwise
variable {G : Type u} [Group G] [Finite G]

theorem exists_sylow_map_eq_of_odd_relIndex {J M : Subgroup G} (hJM : J ≤ M)
    (hodd : Odd (J.relIndex M)) (T : Sylow 2 J) :
    ∃ P : Sylow 2 M, (P : Subgroup M).map M.subtype = (T : Subgroup J).map J.subtype := by
  let TG := (T : Subgroup J).map J.subtype
  have hTGJ : TG ≤ J := Subgroup.map_subtype_le _
  have hTGM : TG ≤ M := hTGJ.trans hJM
  have htwo : IsPGroup 2 (TG.subgroupOf M) := (T.isPGroup.map J.subtype).comap_subtype
  have hTindex : TG.relIndex J = (T : Subgroup J).index := by
    change (TG.comap J.subtype).index = _
    rw [Subgroup.comap_map_eq_self_of_injective J.subtype_injective]
  have hindex : ¬ 2 ∣ (TG.subgroupOf M).index := by
    change ¬ 2 ∣ TG.relIndex M
    rw [← Subgroup.relIndex_mul_relIndex TG J M hTGJ hJM, hTindex]
    intro hdvd
    rcases (Nat.prime_two.dvd_mul).mp hdvd with h | h
    · exact T.not_dvd_index h
    · exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  refine ⟨htwo.toSylow hindex, ?_⟩
  change (TG.subgroupOf M).map M.subtype = TG
  rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hTGM]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G}

theorem exists_pcomplement {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (N : Subgroup G)
    (hPN : (P : Subgroup G) ≤ N) (hNP : N ≤ Subgroup.normalizer ((P : Subgroup G) : Set G)) :
    ∃ F : Subgroup G, F ≤ N ∧ (∀ m ∈ N, ∃ s ∈ (P : Subgroup G), ∃ f ∈ F, m = s * f) ∧
      ∃ s : ℕ, Nat.Coprime p s ∧ ∀ f ∈ F, f ^ s = 1 := by
  have hnorm : ((P : Subgroup G).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hPN).mpr hNP
  have hndvd : ¬ p ∣ ((P : Subgroup G).subgroupOf N).index := by
    intro h
    exact P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le hPN))
  have hcard : Nat.card ((P : Subgroup G).subgroupOf N) =
      p ^ (Nat.card G).factorization p := by
    rw [← P.card_eq_multiplicity]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv
  have hcop : Nat.Coprime (Nat.card ((P : Subgroup G).subgroupOf N))
      ((P : Subgroup G).subgroupOf N).index := by
    rw [hcard]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hndvd)
  obtain ⟨F₀, hF₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  refine ⟨F₀.map N.subtype, Subgroup.map_subtype_le F₀, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨s', f'⟩, hsf⟩ := hF₀.2 ⟨m, hm⟩
    refine ⟨((s' : N) : G), s'.2, ((f' : N) : G), ⟨f', f'.2, rfl⟩, ?_⟩
    have := congrArg Subtype.val hsf
    simpa using this.symm
  · refine ⟨Nat.card F₀, ?_, ?_⟩
    · have := hF₀.symm.index_eq_card
      rw [← this]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hndvd
    · rintro _ ⟨f', hf', rfl⟩
      have h1 : (⟨f', hf'⟩ : F₀) ^ Nat.card F₀ = 1 := pow_card_eq_one'
      have h2 : f' ^ Nat.card F₀ = 1 := congrArg Subtype.val h1
      show ((f' : N) : G) ^ Nat.card F₀ = 1
      rw [← Subgroup.coe_pow, h2]
      rfl

end

section

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem card_sylow_map {K : Subgroup G} (S : Sylow p K) :
    Nat.card ((S : Subgroup K).map K.subtype) = p ^ (Nat.card K).factorization p := by
  rw [Subgroup.card_map_of_injective K.subtype_injective, S.card_eq_multiplicity]

end

section

variable {G : Type} [Group G]

theorem burnsideI25b_mem_smul_sylow {p : ℕ} (g : G) (P : Sylow p G) (x : G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem r1_sylow_inf_normal {K : Type*} [Group K] [Finite K] (S : Sylow 3 K)
    {N : Subgroup K} [N.Normal] :
    ∃ P : Sylow 3 ↥N, (P : Subgroup ↥N) = ((S : Subgroup K) ⊓ N).subgroupOf N := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  classical
  let P : Subgroup ↥N := ((S : Subgroup K) ⊓ N).subgroupOf N
  have hP1 : IsPGroup 3 P := by
    have hSn : IsPGroup 3 (↥((S : Subgroup K) ⊓ N)) := S.isPGroup.to_inf_left
    exact hSn.of_equiv
      (Subgroup.subgroupOfEquivOfLe (H := (S : Subgroup K) ⊓ N) (K := N) inf_le_right).symm
  have hrel1 :
      ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) *
          (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) =
        ((S : Subgroup K) ⊓ N).relIndex ((S : Subgroup K) ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (H := (S : Subgroup K) ⊓ N)
      (K := (S : Subgroup K)) (L := (S : Subgroup K) ⊔ N) inf_le_left le_sup_left
  have hrel2 :
      ((S : Subgroup K) ⊓ N).relIndex N * N.relIndex ((S : Subgroup K) ⊔ N) =
        ((S : Subgroup K) ⊓ N).relIndex ((S : Subgroup K) ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (H := (S : Subgroup K) ⊓ N) (K := N)
      (L := (S : Subgroup K) ⊔ N) inf_le_right le_sup_right
  have h2a : N.relIndex ((S : Subgroup K) ⊔ N) = N.relIndex (S : Subgroup K) :=
    Subgroup.relIndex_sup_right (H := (S : Subgroup K)) (K := N)
  have h2a' : N.relIndex (S : Subgroup K) = ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) :=
    (Subgroup.inf_relIndex_left (H := (S : Subgroup K)) (K := N)).symm
  have hrel2' :
      ((S : Subgroup K) ⊓ N).relIndex N * ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) =
        ((S : Subgroup K) ⊓ N).relIndex ((S : Subgroup K) ⊔ N) := by
    simpa [h2a, h2a'] using hrel2
  have hcanc : ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) ≠ 0 := by
    intro hz
    have hdvd : ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) ∣
        ((S : Subgroup K) ⊓ N).index :=
      Subgroup.relIndex_dvd_index_of_le (H := (S : Subgroup K) ⊓ N)
        (K := (S : Subgroup K)) inf_le_left
    have hSne : ((S : Subgroup K) ⊓ N).index ≠ 0 :=
      (Subgroup.finiteIndex_of_finite (H := (S : Subgroup K) ⊓ N)).index_ne_zero
    exact hSne (eq_zero_of_zero_dvd (by simpa [hz] using hdvd))
  have hrel : ((S : Subgroup K) ⊓ N).relIndex N =
      (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) := by
    have h' : ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) *
          (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) =
        ((S : Subgroup K) ⊓ N).relIndex N *
          ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) :=
      hrel1.trans hrel2'.symm
    have h'' : (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) *
          ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) =
        ((S : Subgroup K) ⊓ N).relIndex N *
          ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K) := by
      simpa [mul_comm] using h'
    exact (Nat.mul_right_cancel (m := ((S : Subgroup K) ⊓ N).relIndex (S : Subgroup K))
      (Nat.pos_of_ne_zero hcanc) h'').symm
  have hP2 : ¬ 3 ∣ P.index := by
    intro hp
    have hp' : 3 ∣ (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) := by
      change 3 ∣ ((S : Subgroup K) ⊓ N).relIndex N at hp
      rwa [hrel] at hp
    have hdvd : (S : Subgroup K).relIndex ((S : Subgroup K) ⊔ N) ∣
        (S : Subgroup K).index :=
      Subgroup.relIndex_dvd_index_of_le (H := (S : Subgroup K))
        (K := (S : Subgroup K) ⊔ N) le_sup_left
    exact S.not_dvd_index (hp'.trans hdvd)
  exact ⟨hP1.toSylow hP2, rfl⟩

open scoped Pointwise in
theorem y10x_exists_conj_sylow {q : ℕ} (hq : q.Prime) {Y : Subgroup G} (Q : Sylow q Y)
    {S : Subgroup G} (hSY : S ≤ Y) (hS : IsPGroup q S) :
    ∃ g : Y, ∀ s ∈ S, ∃ t ∈ (Q : Subgroup Y), (t : G) = (g : G) * s * (g : G)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hS' : IsPGroup q (S.subgroupOf Y) := hS.comap_subtype
  obtain ⟨Q₀, hQ₀⟩ := hS'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y Q₀ Q
  have hconj : MulAut.conj g • (Q₀ : Subgroup Y) = (Q : Subgroup Y) := by
    rw [← Sylow.coe_subgroup_smul, hg]
  refine ⟨g, fun s hs => ?_⟩
  have hsQ₀ : (⟨s, hSY hs⟩ : Y) ∈ Q₀ := hQ₀ (Subgroup.mem_subgroupOf.2 hs)
  have hmem := Subgroup.smul_mem_pointwise_smul (⟨s, hSY hs⟩ : Y) (MulAut.conj g) _ hsQ₀
  rw [hconj] at hmem
  exact ⟨_, hmem, by simp [MulAut.conj_apply]⟩

end

section

variable {X : Type*} [Group X]

theorem map_mk_eq_top_of_isPGroup [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p X)
    (L : Subgroup X) [L.Normal] (hL : IsPGroup p (X ⧸ L)) :
    (P : Subgroup X).map (QuotientGroup.mk' L) = ⊤ := by
  obtain ⟨k, hk⟩ := hL.index ((P : Subgroup X).map (QuotientGroup.mk' L))
  have hdvd := Subgroup.index_map_dvd (P : Subgroup X) (QuotientGroup.mk'_surjective L)
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra hk0
    exact P.not_dvd_index ((dvd_pow_self p hk0).trans hdvd)
  rw [hk0, pow_zero] at hk
  exact Subgroup.index_eq_one.mp hk

end

end

end CFSG

end

namespace CFSG.OddStandard.Solomon75

public theorem sca_exists_conj_le_of_normal {G : Type*} [Group G] [Finite G]
    {A N P : Subgroup G} [N.Normal] (hN : Odd (Nat.card N)) (hP : IsPGroup 2 P)
    (hPAN : P ≤ A ⊔ N) : ∃ o ∈ N, ∀ y ∈ P, o⁻¹ * y * o ∈ A := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAH : A ≤ A ⊔ N := le_sup_left
  have hidxA : ¬ 2 ∣ A.relIndex (A ⊔ N) := by
    have h1 : A.relIndex (A ⊔ N) * Nat.card A = Nat.card ↥(A ⊔ N) := by
      have := Subgroup.relIndex_mul_card A (A ⊔ N)
      rwa [inf_of_le_left hAH] at this
    have h2 : N.relIndex A * Nat.card N = Nat.card ↥(A ⊔ N) := by
      have := Subgroup.relIndex_mul_card N (A ⊔ N)
      rwa [inf_of_le_left (le_sup_right : N ≤ A ⊔ N), Subgroup.relIndex_sup_right] at this
    have h3 : N.relIndex A * Nat.card ↥(N ⊓ A) = Nat.card A := Subgroup.relIndex_mul_card N A
    have hpos : 0 < N.relIndex A := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at h3
      exact Nat.card_pos.ne' h3.symm
    have h4 : N.relIndex A * (A.relIndex (A ⊔ N) * Nat.card ↥(N ⊓ A)) =
        N.relIndex A * Nat.card N := by
      rw [h2, ← h1, ← h3]
      ring
    have h5 := Nat.eq_of_mul_eq_mul_left hpos h4
    intro hd
    exact (Nat.not_even_iff_odd.2 hN) (even_iff_two_dvd.2 (hd.trans ⟨_, h5.symm⟩))
  let A₀ : Subgroup ↥(A ⊔ N) := A.subgroupOf (A ⊔ N)
  obtain ⟨T⟩ : Nonempty (Sylow 2 ↥A₀) := inferInstance
  let T₁ : Subgroup ↥(A ⊔ N) := (T : Subgroup ↥A₀).map A₀.subtype
  have hT₁p : IsPGroup 2 T₁ := T.isPGroup.map A₀.subtype
  have hT₁idx : ¬ 2 ∣ T₁.index := by
    rw [Subgroup.index_map_subtype]
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hd with h | h
    · exact T.not_dvd_index h
    · exact hidxA h
  let S : Sylow 2 ↥(A ⊔ N) := hT₁p.toSylow hT₁idx
  have hPH : IsPGroup 2 (P.subgroupOf (A ⊔ N)) := hP.comap_subtype
  obtain ⟨Q, hQ⟩ := hPH.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq ↥(A ⊔ N) S Q
  have hh' : (h : G) ∈ N ⊔ A := by
    rw [sup_comm]
    exact h.2
  obtain ⟨n, hn, a, ha, hna⟩ := Subgroup.mem_sup_of_normal_left.1 hh'
  refine ⟨n, hn, fun y hy => ?_⟩
  have hyH : y ∈ A ⊔ N := hPAN hy
  have hyQ : (⟨y, hyH⟩ : ↥(A ⊔ N)) ∈ (Q : Subgroup ↥(A ⊔ N)) :=
    hQ (show (⟨y, hyH⟩ : ↥(A ⊔ N)) ∈ P.subgroupOf (A ⊔ N) from hy)
  rw [← hh, mem_conj_sylow] at hyQ
  have h1 : h⁻¹ * ⟨y, hyH⟩ * h ∈ A₀ := by
    have hT : h⁻¹ * ⟨y, hyH⟩ * h ∈ T₁ := (IsPGroup.mem_toSylow hT₁p hT₁idx).1 hyQ
    obtain ⟨w, -, hw⟩ := hT
    rw [← hw]
    exact w.2
  have h2 : (h : G)⁻¹ * y * h ∈ A := Subgroup.mem_subgroupOf.1 h1
  have e : n⁻¹ * y * n = a * ((h : G)⁻¹ * y * h) * a⁻¹ := by
    rw [← hna]
    group
  rw [e]
  exact A.mul_mem (A.mul_mem ha h2) (A.inv_mem ha)

end CFSG.OddStandard.Solomon75

namespace CFSG.RankThree.PartTwo.Sec4.L34Odd

public theorem exists_conj_le_of_not_dvd_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (M : Subgroup G) (hM : ¬ p ∣ M.index) {R : Subgroup G} (hR : IsPGroup p R) :
    ∃ c : G, R.map (MulAut.conj c).toMonoidHom ≤ M := by
  obtain ⟨S0⟩ : Nonempty (Sylow p M) := inferInstance
  set S1 : Subgroup G := (S0 : Subgroup M).map M.subtype with hS1def
  have hS1 : IsPGroup p S1 := S0.isPGroup.map M.subtype
  have hidx : ¬ p ∣ S1.index := by
    rw [hS1def, Subgroup.index_map_subtype]
    intro h
    rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
    · exact S0.not_dvd_index h
    · exact hM h
  obtain ⟨c, hc⟩ := exists_map_conj_le_sylow (hS1.toSylow hidx) hR
  refine ⟨c, hc.trans ?_⟩
  rw [IsPGroup.toSylow_coe]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end CFSG.RankThree.PartTwo.Sec4.L34Odd

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem sca_exists_conj_le {A O P : Subgroup X} (hAO : A ≤ normalizer (O : Set X))
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P) (hPAO : P ≤ A ⊔ O) :
    ∃ o ∈ O, ∀ y ∈ P, o⁻¹ * y * o ∈ A := by
  have hOD : O ≤ normalizer (O : Set X) := Subgroup.le_normalizer
  have hPD : P ≤ normalizer (O : Set X) := hPAO.trans (sup_le hAO hOD)
  have hMn : (O.subgroupOf (normalizer (O : Set X))).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hOD).2 le_rfl
  have hO' : Odd (Nat.card (O.subgroupOf (normalizer (O : Set X)))) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hOD).toEquiv]
    exact hO
  have hP' : IsPGroup 2 (P.subgroupOf (normalizer (O : Set X))) := hP.comap_subtype
  have hPAO' : P.subgroupOf (normalizer (O : Set X)) ≤
      A.subgroupOf (normalizer (O : Set X)) ⊔ O.subgroupOf (normalizer (O : Set X)) := by
    rw [← Subgroup.subgroupOf_sup hAO hOD]
    exact fun y hy => hPAO hy
  obtain ⟨o, ho, hoP⟩ := sca_exists_conj_le_of_normal hO' hP' hPAO'
  exact ⟨(o : X), Subgroup.mem_subgroupOf.1 ho, fun y hy =>
    Subgroup.mem_subgroupOf.1 (hoP ⟨y, hPD hy⟩ hy)⟩

end CFSG.OddStandard.Solomon75
