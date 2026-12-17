module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Defs.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.Basic`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open Subgroup in
theorem burnsideJ4NP_centralizer_sup_zpowers {G : Type*} [Group G] (X : Subgroup G) (v : G) :
    centralizer ((X ⊔ zpowers v : Subgroup G) : Set G) =
      centralizer (X : Set G) ⊓ centralizer ({v} : Set G) := by
  ext g
  simp only [mem_inf, mem_centralizer_iff, SetLike.mem_coe, Set.mem_singleton_iff,
    forall_eq]
  constructor
  · intro h
    exact ⟨fun k hk => h k (mem_sup_left hk), h v (mem_sup_right (mem_zpowers v))⟩
  · rintro ⟨h1, h2⟩ k hk
    have hle : X ⊔ zpowers v ≤ centralizer ({g} : Set G) :=
      sup_le (fun a ha => mem_centralizer_singleton_iff.2 (h1 a ha))
        (zpowers_le.2 (mem_centralizer_singleton_iff.2 h2))
    exact mem_centralizer_singleton_iff.1 (hle hk)

theorem centralizer_sup_eq_inf {G : Type*} [Group G] (H K : Subgroup G) :
    Subgroup.centralizer ((H ⊔ K : Subgroup G) : Set G) =
      Subgroup.centralizer (H : Set G) ⊓ Subgroup.centralizer (K : Set G) := by
  rw [Subgroup.sup_eq_closure, Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_inf, Set.forall_mem_union]

theorem centralizer_zpowers_sup_zpowers {G : Type*} [Group G] (a b : G) :
    Subgroup.centralizer ((Subgroup.zpowers a ⊔ Subgroup.zpowers b : Subgroup G) : Set G) =
      Subgroup.centralizer ({a} : Set G) ⊓ Subgroup.centralizer ({b} : Set G) := by
  rw [Subgroup.sup_eq_closure, Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_union, SetLike.mem_coe,
    Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨fun y hy => hy ▸ h a (Or.inl (Subgroup.mem_zpowers a)),
      fun y hy => hy ▸ h b (Or.inr (Subgroup.mem_zpowers b))⟩
  · rintro ⟨h1, h2⟩ y (hy | hy)
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      exact ((Commute.zpow_left (h1 a rfl) k)).eq
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      exact ((Commute.zpow_left (h2 b rfl) k)).eq

open Subgroup in
theorem closure_triple_eq_sup {G : Type*} [Group G] (v ξ g : G) :
    closure ({v, ξ, g} : Set G) = closure ({v, ξ} : Set G) ⊔ zpowers g := by
  apply le_antisymm
  · rw [closure_le]
    rintro y (rfl | rfl | rfl)
    · exact mem_sup_left (subset_closure (Set.mem_insert _ _))
    · exact mem_sup_left (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact mem_sup_right (mem_zpowers _)
  · refine sup_le (closure_mono fun x hx => ?_) ?_
    · rcases hx with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [zpowers_le]
      exact subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

open scoped commutatorElement Pointwise in
open Subgroup in
set_option maxRecDepth 100000 in
theorem commutator_mem_of_abelian {G : Type*} [Group G] {N H : Subgroup G}
    (hH : H ≤ normalizer (N : Set G)) (hab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) {x y : G}
    (hx : x ∈ N ⊔ H) (hy : y ∈ N ⊔ H) : ⁅x, y⁆ ∈ N := by
  have hmem : ∀ {z : G}, z ∈ N ⊔ H → z ∈ (N : Set G) * (H : Set G) := fun hz => by
    rw [← coe_mul_of_right_le_normalizer_left N H hH]
    exact hz
  obtain ⟨n₁, hn₁, h₁, hh₁, rfl⟩ := hmem hx
  obtain ⟨n₂, hn₂, h₂, hh₂, rfl⟩ := hmem hy
  have hc : h₂ * h₁⁻¹ = h₁⁻¹ * h₂ :=
    calc h₂ * h₁⁻¹ = h₁⁻¹ * (h₁ * h₂) * h₁⁻¹ := by group
      _ = h₁⁻¹ * (h₂ * h₁) * h₁⁻¹ := by rw [hab h₁ hh₁ h₂ hh₂]
      _ = h₁⁻¹ * h₂ := by group
  have e : ⁅n₁ * h₁, n₂ * h₂⁆ =
      n₁ * (h₁ * n₂ * h₁⁻¹) * (h₂ * n₁⁻¹ * h₂⁻¹) * n₂⁻¹ := by
    rw [commutatorElement_def]
    calc n₁ * h₁ * (n₂ * h₂) * (n₁ * h₁)⁻¹ * (n₂ * h₂)⁻¹
        = n₁ * h₁ * n₂ * (h₂ * h₁⁻¹) * n₁⁻¹ * h₂⁻¹ * n₂⁻¹ := by group
      _ = n₁ * h₁ * n₂ * (h₁⁻¹ * h₂) * n₁⁻¹ * h₂⁻¹ * n₂⁻¹ := by rw [hc]
      _ = n₁ * (h₁ * n₂ * h₁⁻¹) * (h₂ * n₁⁻¹ * h₂⁻¹) * n₂⁻¹ := by group
  rw [e]
  exact mul_mem (mul_mem (mul_mem hn₁ ((mem_normalizer_iff.1 (hH hh₁) n₂).1 hn₂))
    ((mem_normalizer_iff.1 (hH hh₂) _).1 (inv_mem hn₁))) (inv_mem hn₂)

open scoped commutatorElement Pointwise in
open Subgroup in
theorem commutator_mem_of_sup_cyclic {M : Type*} [Group M] (E C : Subgroup M) [E.Normal]
    (hC : IsCyclic C) (hsup : E ⊔ C = ⊤) (g h : M) : ⁅g, h⁆ ∈ E := by
  have hmem : ∀ x : M, ∃ c ∈ C, (x : M ⧸ E) = (c : M ⧸ E) := by
    intro x
    have hx : x ∈ (E : Set M) * (C : Set M) := by
      rw [← Subgroup.normal_mul, hsup]
      exact Set.mem_univ x
    obtain ⟨e, he, c, hc, rfl⟩ := hx
    refine ⟨c, hc, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff e).mpr he, one_mul]
  obtain ⟨c₁, hc₁, h₁⟩ := hmem g
  obtain ⟨c₂, hc₂, h₂⟩ := hmem h
  have hcomm : c₁ * c₂ = c₂ * c₁ := by
    have := (IsCyclic.commGroup (α := C)).mul_comm ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact congrArg Subtype.val this
  have : QuotientGroup.mk' E ⁅g, h⁆ = 1 := by
    have e1 : QuotientGroup.mk' E g = QuotientGroup.mk' E c₁ := h₁
    have e2 : QuotientGroup.mk' E h = QuotientGroup.mk' E c₂ := h₂
    rw [map_commutatorElement, e1, e2, ← map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr hcomm, map_one]
  exact (QuotientGroup.eq_one_iff _).mp this

theorem conj_mem_sup_zpowers {X : Type*} [Group X] {s t y : X}
    (hs : y * s * y⁻¹ ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t)
    (ht : y * t * y⁻¹ ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t)
    {z : X} (hz : z ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t) :
    y * z * y⁻¹ ∈ Subgroup.zpowers s ⊔ Subgroup.zpowers t := by
  have hle : Subgroup.zpowers s ⊔ Subgroup.zpowers t ≤
      (Subgroup.zpowers s ⊔ Subgroup.zpowers t).comap (MulAut.conj y).toMonoidHom :=
    sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_comap.mpr hs))
      (Subgroup.zpowers_le.mpr (Subgroup.mem_comap.mpr ht))
  exact Subgroup.mem_comap.mp (hle hz)

theorem exists_conj_eq_of_mem_sup_centralizer {Y : Type} [Group Y] (J : Subgroup Y) {e : Y}
    (he : e ∈ J ⊔ Subgroup.centralizer (J : Set Y)) :
    ∃ j ∈ J, ∀ y ∈ J, e * y * e⁻¹ = j * y * j⁻¹ := by
  have h1 : e ∈ ((J ⊔ Subgroup.centralizer (J : Set Y) : Subgroup Y) : Set Y) := he
  rw [Subgroup.coe_mul_of_right_le_normalizer_left J _
    (Subgroup.centralizer_le_normalizer _)] at h1
  obtain ⟨j, hj, c, hc, rfl⟩ := h1
  refine ⟨j, hj, fun y hy => ?_⟩
  have h2 : y * c = c * y := Subgroup.mem_centralizer_iff.1 hc y hy
  have h3 : c * y * c⁻¹ = y := by rw [← h2]; group
  calc j * c * y * (j * c)⁻¹ = j * (c * y * c⁻¹) * j⁻¹ := by group
    _ = j * y * j⁻¹ := by rw [h3]

theorem exists_eq_zpow_mul {G : Type*} [Group G] {x : G} {H : Subgroup G}
    (hH : H ≤ Subgroup.centralizer ({x} : Set G)) {a : G} (ha : a ∈ Subgroup.zpowers x ⊔ H) :
    ∃ i : ℤ, ∃ h ∈ H, a = x ^ i * h := by
  have hle : Subgroup.zpowers x ≤ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro h
    have hc : ∀ k ∈ H, x * k = k * x := fun k hk =>
      (Subgroup.mem_centralizer_singleton_iff.1 (hH hk)).symm
    constructor
    · intro hh
      have : x * h * x⁻¹ = h := by rw [hc h hh]; group
      rw [this]; exact hh
    · intro hh
      have h2 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
      have h3 : x⁻¹ * (x * h * x⁻¹) = (x * h * x⁻¹) * x⁻¹ := by
        have := hc (x * h * x⁻¹) hh
        calc x⁻¹ * (x * h * x⁻¹) = x⁻¹ * (x * h * x⁻¹) * x * x⁻¹ := by group
          _ = x⁻¹ * (x * (x * h * x⁻¹)) * x⁻¹ := by rw [this]; group
          _ = (x * h * x⁻¹) * x⁻¹ := by group
      rw [h3] at h2
      have h4 : (x * h * x⁻¹) * x⁻¹ * x = x * h * x⁻¹ := by group
      rw [h4] at h2
      rw [← h2]; exact hh
  have hset := Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.zpowers x) H hle
  have ha' : a ∈ ((Subgroup.zpowers x ⊔ H : Subgroup G) : Set G) := ha
  rw [hset] at ha'
  obtain ⟨y, hy, h, hh, rfl⟩ := ha'
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact ⟨i, h, hh, rfl⟩

theorem exists_mul_of_mem_sup_of_le_centralizer {Q : Type*} [Group Q] {A B : Subgroup Q}
    (hBA : B ≤ Subgroup.centralizer (A : Set Q)) {y : Q} (hy : y ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, y = a * b := by
  have hAB : A ≤ Subgroup.normalizer (B : Set Q) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have hc : a * h = h * a := Subgroup.mem_centralizer_iff.mp (hBA hh) a ha
      have e : a * h * a⁻¹ = h := by rw [hc, mul_inv_cancel_right]
      rw [e]
      exact hh
    · intro hh
      have hc : a⁻¹ * (a * h * a⁻¹) = (a * h * a⁻¹) * a⁻¹ :=
        Subgroup.mem_centralizer_iff.mp (hBA hh) a⁻¹ (Subgroup.inv_mem _ ha)
      have e : h = a⁻¹ * (a * h * a⁻¹) * a := by group
      have e' : a⁻¹ * (a * h * a⁻¹) * a = a * h * a⁻¹ := by rw [hc, inv_mul_cancel_right]
      rw [e, e']
      exact hh
  have hy' : y ∈ ((A ⊔ B : Subgroup Q) : Set Q) := hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B hAB] at hy'
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hy'
  exact ⟨a, ha, b, hb, hab.symm⟩

open scoped Pointwise in
theorem exists_mul_zpow_of_mem_sup_zpowers {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hc : ∀ h ∈ H, h * g = g * h) {x : G} (hx : x ∈ H ⊔ Subgroup.zpowers g) :
    ∃ h ∈ H, ∃ m : ℤ, x = h * g ^ m := by
  have hgN : g ∈ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      rw [← hc n hn, mul_inv_cancel_right]
      exact hn
    · intro hn
      have h1 := hc _ hn
      have h2 : n = g * n * g⁻¹ := by
        calc n = g⁻¹ * (g * n * g⁻¹ * g) := by group
          _ = g⁻¹ * (g * (g * n * g⁻¹)) := by rw [h1]
          _ = g * n * g⁻¹ := by group
      rw [h2]
      exact hn
  have hx' : x ∈ ((H : Set G) * (Subgroup.zpowers g : Set G)) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left H (Subgroup.zpowers g)
      ((Subgroup.zpowers_le).mpr hgN)]
    exact hx
  obtain ⟨h, hh, t, ht, rfl⟩ := Set.mem_mul.mp hx'
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact ⟨h, hh, m, rfl⟩

open scoped commutatorElement in
open Subgroup in
theorem exists_twoPart_map {H Q : Type*} [Group H] [Finite H] [Group Q] (φ : H →* Q) (x : H)
    {k : ℕ} (hk : φ x ^ 2 ^ k = 1) :
    ∃ y ∈ zpowers x, (∃ m : ℕ, y ^ 2 ^ m = 1) ∧ φ y = φ x := by
  set n := orderOf x with hn
  set a := n.factorization 2 with ha
  set o := n / 2 ^ a with ho
  have hn0 : n ≠ 0 := (orderOf_pos x).ne'
  have hno : 2 ^ a * o = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc2o : Nat.Coprime 2 o := Nat.coprime_ordCompl Nat.prime_two hn0
  have h1 : (x ^ o) ^ 2 ^ a = 1 := by
    rw [← pow_mul, mul_comm, hno, hn, pow_orderOf_eq_one]
  have hcop : Nat.Coprime o (orderOf (φ x)) := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
    rw [hj]
    exact Nat.Coprime.pow_right j hc2o.symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(x ^ o) ^ m, pow_mem (pow_mem (mem_zpowers x) _) _, ⟨a, ?_⟩, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
  · rw [map_pow, map_pow, hm]

theorem g119_mem_or_mul_mem_of_sup_zpowers {G : Type*} [Group G] {N : Subgroup G} {a : G}
    (ha : a * a = 1) (hnorm : ∀ n ∈ N, a * n * a⁻¹ ∈ N) {g : G}
    (hg : g ∈ N ⊔ Subgroup.zpowers a) : g ∈ N ∨ g * a ∈ N := by
  have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have haN : a ∈ Subgroup.normalizer (N : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨hnorm h, fun hh => ?_⟩
    have := hnorm _ hh
    rwa [hinv, show a * (a * h * a) * a = (a * a) * h * (a * a) by group, ha, one_mul,
      mul_one] at this
  have hzN : Subgroup.zpowers a ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.zpowers_le.mpr haN
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N (Subgroup.zpowers a) hzN]
    at hg
  obtain ⟨n, hn, y, hy, rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ha
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rwa [zpow_mul, h2, one_zpow, mul_one]
  · right
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, mul_assoc, ha, mul_one]
    exact hn

theorem gfr1_mem_sup {Y : Type*} [Group Y] {g : Y} {K : Subgroup Y}
    (hg : ∀ k ∈ K, g * k = k * g) {x : Y} (hx : x ∈ Subgroup.zpowers g ⊔ K) :
    ∃ (i : ℤ) (k : Y), k ∈ K ∧ x = g ^ i * k := by
  have hc : ∀ k ∈ K, ∀ i : ℤ, g ^ i * k = k * g ^ i := fun k hk i =>
    (Commute.zpow_left (show Commute g k from hg k hk) i).eq
  let S : Subgroup Y :=
    { carrier := {x | ∃ (i : ℤ) (k : Y), k ∈ K ∧ x = g ^ i * k}
      one_mem' := ⟨0, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, k, hk, rfl⟩ ⟨j, k', hk', rfl⟩
        refine ⟨i + j, k * k', K.mul_mem hk hk', ?_⟩
        rw [zpow_add, mul_assoc, ← mul_assoc k, ← hc k hk j, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro _ ⟨i, k, hk, rfl⟩
        refine ⟨-i, k⁻¹, K.inv_mem hk, ?_⟩
        have := hc k⁻¹ (K.inv_mem hk) (-i)
        rw [mul_inv_rev, this, zpow_neg] }
  have hle : Subgroup.zpowers g ⊔ K ≤ S := by
    refine sup_le ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, 1, K.one_mem, by simp⟩
    · intro k hk
      exact ⟨0, k, hk, by simp⟩
  exact hle hx

theorem le_centralizer_sup' {Γ : Type*} [Group Γ] {P Q R : Subgroup Γ}
    (hP : R ≤ Subgroup.centralizer (P : Set Γ)) (hQ : R ≤ Subgroup.centralizer (Q : Set Γ)) :
    R ≤ Subgroup.centralizer ((P ⊔ Q : Subgroup Γ) : Set Γ) := by
  intro r hr
  have hle : P ⊔ Q ≤ Subgroup.centralizer ({r} : Set Γ) := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subgroup.mem_centralizer_iff.1 (hP hr) x hx
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subgroup.mem_centralizer_iff.1 (hQ hr) x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact Subgroup.mem_centralizer_singleton_iff.1 (hle hy)

open Subgroup in
theorem lift_exists_zpow_mul {G : Type*} [Group G] {a b x : G} (hab : a * b = b * a)
    (hx : x ∈ zpowers a ⊔ zpowers b) : ∃ i j : ℤ, x = a ^ i * b ^ j := by
  have hc : ∀ i j : ℤ, b ^ j * a ^ i = a ^ i * b ^ j := fun i j =>
    (Commute.zpow_zpow hab i j).eq.symm
  let P : Subgroup G :=
    { carrier := {g | ∃ i j : ℤ, g = a ^ i * b ^ j}
      mul_mem' := by
        rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
        refine ⟨i + k, j + l, ?_⟩
        rw [zpow_add, zpow_add]
        calc a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ i * (b ^ j * a ^ k) * b ^ l := by group
          _ = a ^ i * (a ^ k * b ^ j) * b ^ l := by rw [hc]
          _ = a ^ i * a ^ k * (b ^ j * b ^ l) := by group
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        refine ⟨-i, -j, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, hc] }
  have hle : zpowers a ⊔ zpowers b ≤ P := sup_le
    (zpowers_le.mpr ⟨1, 0, by simp⟩) (zpowers_le.mpr ⟨0, 1, by simp⟩)
  exact hle hx

theorem mem_centralizer_sup_iff {G : Type*} [Group G] {A B : Subgroup G} {g : G} :
    g ∈ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) ↔
      g ∈ Subgroup.centralizer (A : Set G) ∧ g ∈ Subgroup.centralizer (B : Set G) := by
  constructor
  · intro h
    exact ⟨Subgroup.centralizer_le (SetLike.coe_subset_coe.2 le_sup_left) h,
      Subgroup.centralizer_le (SetLike.coe_subset_coe.2 le_sup_right) h⟩
  · rintro ⟨hA, hB⟩
    rw [Subgroup.mem_centralizer_iff]
    have hle : A ⊔ B ≤ Subgroup.centralizer ({g} : Set G) := by
      refine sup_le (fun a ha => ?_) (fun b hb => ?_)
      · exact Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_iff.1 hA a ha)
      · exact Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_iff.1 hB b hb)
    intro h hh
    exact Subgroup.mem_centralizer_singleton_iff.1 (hle hh)

open scoped Pointwise in
open Subgroup in
theorem mem_normalizer_sup_centralizer {G : Type} [Group G] {L : Subgroup G} {n : G}
    (hn : n ∈ normalizer (L : Set G)) :
    n ∈ normalizer ((L ⊔ centralizer (L : Set G) : Subgroup G) : Set G) := by
  refine Subgroup.normalizer_le_normalizer_sup_of_normalizer_le_left ?_ hn
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro c
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hc l hl
    have hml : m⁻¹ * l * m ∈ L := (Subgroup.mem_normalizer_iff''.mp hm l).mp hl
    have h1 := hc (m⁻¹ * l * m) hml
    calc l * (m * c * m⁻¹) = m * ((m⁻¹ * l * m) * c) * m⁻¹ := by group
      _ = m * (c * (m⁻¹ * l * m)) * m⁻¹ := by rw [h1]
      _ = (m * c * m⁻¹) * l := by group
  · intro hc l hl
    have hml : m * l * m⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.mp hm l).mp hl
    have h1 := hc (m * l * m⁻¹) hml
    calc l * c = m⁻¹ * ((m * l * m⁻¹) * (m * c * m⁻¹)) * m := by group
      _ = m⁻¹ * ((m * c * m⁻¹) * (m * l * m⁻¹)) * m := by rw [h1]
      _ = c * l := by group

lemma mem_sup_central {U : Type} [Group U] {K Z : Subgroup U}
    (hZ : Z ≤ Subgroup.center U) {x : U} : x ∈ K ⊔ Z ↔ ∃ k ∈ K, ∃ z ∈ Z, k * z = x := by
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  exact Subgroup.mem_sup_of_normal_right

open Subgroup in
theorem mem_sup_zpowers_of_sq_mem {G : Type*} [Group G] {H : Subgroup G} {u : G}
    (hu : u ∈ normalizer (H : Set G)) (hu2 : u * u ∈ H) {b : G} :
    b ∈ H ⊔ zpowers u ↔ b ∈ H ∨ b * u⁻¹ ∈ H := by
  constructor
  · intro hb
    have hle : zpowers u ≤ normalizer (H : Set G) := by
      rw [zpowers_le]
      exact hu
    rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left H _ hle] at hb
    obtain ⟨k, hk, y, hy, rfl⟩ := hb
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
    change k * u ^ j ∈ H ∨ k * u ^ j * u⁻¹ ∈ H
    have h2 : u ^ (2 : ℤ) ∈ H := by
      rw [zpow_two]
      exact hu2
    have hj : u ^ j = (u ^ (2 : ℤ)) ^ (j / 2) * u ^ (j % 2) := by
      rw [← zpow_mul, ← zpow_add]
      congr 1
      omega
    rcases Int.emod_two_eq_zero_or_one j with h0 | h1
    · left
      rw [hj, h0, zpow_zero, mul_one]
      exact mul_mem hk (zpow_mem h2 _)
    · right
      rw [hj, h1, zpow_one, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact mul_mem hk (zpow_mem h2 _)
  · rintro (hb | hb)
    · exact mem_sup_left hb
    · have e : b = b * u⁻¹ * u := by group
      rw [e]
      exact mul_mem (mem_sup_left hb) (mem_sup_right (mem_zpowers u))

open scoped commutatorElement in
open Subgroup in
theorem pair_le_sup {Γ : Type} [Group Γ] {K : Subgroup Γ} {yh c k : Γ} (hyh : yh ∈ K)
    (hc : c ∈ centralizer (K : Set Γ)) (hk : k ∈ K) :
    Subgroup.closure ({yh * c, k * (yh * c) * k⁻¹} : Set Γ) ≤ K ⊔ zpowers c := by
  have hcK : ∀ x ∈ K, x * c = c * x := fun x hx => (Subgroup.mem_centralizer_iff.mp hc x hx)
  rw [Subgroup.closure_le]
  have h1 : yh * c ∈ K ⊔ zpowers c :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left hyh) (Subgroup.mem_sup_right (mem_zpowers c))
  have h2 : k * (yh * c) * k⁻¹ = (k * yh * k⁻¹) * c := by
    have : k * c * k⁻¹ = c := by rw [hcK k hk]; group
    calc k * (yh * c) * k⁻¹ = k * yh * (k⁻¹ * k) * c * k⁻¹ := by group
      _ = k * yh * k⁻¹ * (k * c * k⁻¹) := by group
      _ = (k * yh * k⁻¹) * c := by rw [this]
  rintro _ (rfl | rfl)
  · exact h1
  · rw [h2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mul_mem _
      (Subgroup.mul_mem _ hk hyh) (Subgroup.inv_mem _ hk)))
      (Subgroup.mem_sup_right (mem_zpowers c))

theorem primary_centralizer_join_le_normalizer {group : Type*} [Group group]
    (primary : Subgroup group) :
    primary ⊔ Subgroup.centralizer (primary : Set group) ≤ Subgroup.normalizer (primary : Set group) :=
  sup_le Subgroup.le_normalizer (Subgroup.centralizer_le_normalizer _)

theorem sq_mem_of_mem_sup_zpowers {G : Type*} [Group G] {N : Subgroup G} {s : G}
    (hs : s ^ 2 = 1) (hN : s ∈ Subgroup.normalizer (N : Set G)) {g : G}
    (hg : g ∈ N ⊔ Subgroup.zpowers s) : g ^ 2 ∈ N := by
  have hconj : ∀ z ∈ Subgroup.zpowers s, ∀ n ∈ N, z * n * z⁻¹ ∈ N :=
    Subgroup.le_normalizer_iff.mp (Subgroup.zpowers_le.mpr hN)
  have hpow2 : ∀ z ∈ Subgroup.zpowers s, z ^ 2 = 1 := by
    intro z hz
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact dvd_trans (orderOf_dvd_of_mem_zpowers hz) (orderOf_dvd_iff_pow_eq_one.mpr hs)
  have key : ∀ x ∈ Subgroup.closure ((N : Set G) ∪ (Subgroup.zpowers s : Set G)),
      ∃ n ∈ N, ∃ m : ℤ, x = n * s ^ m := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
        rw [Set.mem_union] at hy
        rcases hy with hyN | hyz
        · exact ⟨y, hyN, 0, by simp⟩
        · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hyz
          exact ⟨1, N.one_mem, m, by rw [← hm]; simp⟩
    | one => exact ⟨1, N.one_mem, 0, by simp⟩
    | mul y z _ _ ihy ihz =>
        obtain ⟨n1, hn1, m1, rfl⟩ := ihy
        obtain ⟨n2, hn2, m2, rfl⟩ := ihz
        refine ⟨n1 * (s ^ m1 * n2 * (s ^ m1)⁻¹),
          N.mul_mem hn1 (hconj (s ^ m1) (Subgroup.mem_zpowers_iff.mpr ⟨m1, rfl⟩) n2 hn2),
          m1 + m2, ?_⟩
        rw [zpow_add]
        group
    | inv y _ ih =>
        obtain ⟨n, hn, m, rfl⟩ := ih
        refine ⟨(s ^ m)⁻¹ * n⁻¹ * s ^ m, ?_, -m, ?_⟩
        · have h := hconj (s ^ (-m)) (Subgroup.mem_zpowers_iff.mpr ⟨-m, rfl⟩) n⁻¹
            (N.inv_mem hn)
          simpa [zpow_neg] using h
        · rw [zpow_neg]
          group
  obtain ⟨n, hn, m, hgm⟩ := key g (Subgroup.sup_eq_closure N (Subgroup.zpowers s) ▸ hg)
  rw [hgm]
  have hz2 : (s ^ m) ^ 2 = 1 := hpow2 (s ^ m) (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩)
  have hzN : (s ^ m) * n * (s ^ m)⁻¹ ∈ N :=
    hconj (s ^ m) (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩) n hn
  have hdecomp : (n * s ^ m) ^ 2 = n * ((s ^ m) * n * (s ^ m)⁻¹) * (s ^ m) ^ 2 := by
    simp only [pow_two]
    group
  rw [hdecomp, hz2, mul_one]
  exact N.mul_mem hn hzN

theorem sup_centralizer_conj {G : Type*} [Group G] (g x₁ x₂ x₃ : G)
    (h : Subgroup.centralizer ({x₁} : Set G) ⊔ Subgroup.centralizer ({x₂} : Set G) ⊔
      Subgroup.centralizer ({x₃} : Set G) = ⊤) :
    Subgroup.centralizer ({g * x₁ * g⁻¹} : Set G) ⊔ Subgroup.centralizer ({g * x₂ * g⁻¹} : Set G) ⊔
      Subgroup.centralizer ({g * x₃ * g⁻¹} : Set G) = ⊤ := by
  have hle : ∀ y : G, (Subgroup.centralizer ({y} : Set G)).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ({g * y * g⁻¹} : Set G) := by
    intro y z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w * y = y * w := Subgroup.mem_centralizer_singleton_iff.mp hw
    rw [Subgroup.mem_centralizer_singleton_iff]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc g * w * g⁻¹ * (g * y * g⁻¹) = g * (w * y) * g⁻¹ := by group
      _ = g * (y * w) * g⁻¹ := by rw [hw']
      _ = g * y * g⁻¹ * (g * w * g⁻¹) := by group
  rw [eq_top_iff]
  intro y _
  have hy : g⁻¹ * y * g ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
  rw [← h] at hy
  have hy' : y ∈ ((Subgroup.centralizer ({x₁} : Set G) ⊔ Subgroup.centralizer ({x₂} : Set G) ⊔
      Subgroup.centralizer ({x₃} : Set G)).map (MulAut.conj g).toMonoidHom) :=
    ⟨g⁻¹ * y * g, hy, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
  rw [Subgroup.map_sup, Subgroup.map_sup] at hy'
  exact (sup_le_sup (sup_le_sup (hle x₁) (hle x₂)) (hle x₃)) hy'

theorem sup_centralizer_of_equiv {G H : Type*} [Group G] [Group H] (φ : G ≃* H) (y₁ y₂ y₃ : G)
    (h : Subgroup.centralizer ({φ y₁} : Set H) ⊔ Subgroup.centralizer ({φ y₂} : Set H) ⊔
      Subgroup.centralizer ({φ y₃} : Set H) = ⊤) :
    Subgroup.centralizer ({y₁} : Set G) ⊔ Subgroup.centralizer ({y₂} : Set G) ⊔
      Subgroup.centralizer ({y₃} : Set G) = ⊤ := by
  have key : ∀ y : G, ∀ z ∈ Subgroup.centralizer ({φ y} : Set H),
      φ.symm z ∈ Subgroup.centralizer ({y} : Set G) := by
    intro y z hz
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    apply φ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hz
  set T := Subgroup.centralizer ({y₁} : Set G) ⊔ Subgroup.centralizer ({y₂} : Set G) ⊔
    Subgroup.centralizer ({y₃} : Set G) with hT
  rw [eq_top_iff]
  intro g _
  have hg : φ g ∈ Subgroup.centralizer ({φ y₁} : Set H) ⊔ Subgroup.centralizer ({φ y₂} : Set H) ⊔
      Subgroup.centralizer ({φ y₃} : Set H) := by
    rw [h]
    exact Subgroup.mem_top _
  have hle : Subgroup.centralizer ({φ y₁} : Set H) ⊔ Subgroup.centralizer ({φ y₂} : Set H) ⊔
      Subgroup.centralizer ({φ y₃} : Set H) ≤ T.comap φ.symm.toMonoidHom := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro z hz
      exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (key y₁ z hz))
    · intro z hz
      exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (key y₂ z hz))
    · intro z hz
      exact Subgroup.mem_sup_right (key y₃ z hz)
  have := hle hg
  simpa using this

section

open Equiv
variable {G : Type*} [Group G]

set_option autoImplicit false in
set_option linter.unusedSectionVars false in
theorem sup_centralizer_eq_top_conj {a b : G}
    (h : Subgroup.centralizer ({a} : Set G) ⊔ Subgroup.centralizer ({b} : Set G) = ⊤) (g : G) :
    Subgroup.centralizer ({g * a * g⁻¹} : Set G) ⊔ Subgroup.centralizer ({g * b * g⁻¹} : Set G) =
      ⊤ := by
  have key : ∀ c : G, (Subgroup.centralizer ({c} : Set G)).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ({g * c * g⁻¹} : Set G) := by
    intro c y hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hy₀' : y₀ ∈ Subgroup.centralizer ({c} : Set G) := hy₀
    rw [Subgroup.mem_centralizer_singleton_iff] at hy₀' ⊢
    show (g * y₀ * g⁻¹) * (g * c * g⁻¹) = (g * c * g⁻¹) * (g * y₀ * g⁻¹)
    calc g * y₀ * g⁻¹ * (g * c * g⁻¹) = g * (y₀ * c) * g⁻¹ := by group
      _ = g * (c * y₀) * g⁻¹ := by rw [hy₀']
      _ = g * c * g⁻¹ * (g * y₀ * g⁻¹) := by group
  rw [eq_top_iff]
  intro x _
  have hx : g⁻¹ * x * g ∈
      Subgroup.centralizer ({a} : Set G) ⊔ Subgroup.centralizer ({b} : Set G) :=
    h ▸ Subgroup.mem_top _
  have hmap : (Subgroup.centralizer ({a} : Set G) ⊔ Subgroup.centralizer ({b} : Set G)).map
      (MulAut.conj g).toMonoidHom ≤
        Subgroup.centralizer ({g * a * g⁻¹} : Set G) ⊔
          Subgroup.centralizer ({g * b * g⁻¹} : Set G) := by
    rw [Subgroup.map_sup]
    exact sup_le_sup (key a) (key b)
  refine hmap ⟨g⁻¹ * x * g, hx, ?_⟩
  show g * (g⁻¹ * x * g) * g⁻¹ = x
  group

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem comm_sup_zpowers {x y : G} (h : x * y = y * x) :
    ∀ a ∈ zpowers x ⊔ zpowers y, ∀ b ∈ zpowers x ⊔ zpowers y, a * b = b * a := by
  have hxy : Commute x y := h
  have hx : zpowers x ⊔ zpowers y ≤ centralizer ((zpowers x : Subgroup G) : Set G) := by
    refine sup_le ?_ ?_
    · rw [zpowers_le, mem_centralizer_iff]
      intro g hg
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hg
      exact ((Commute.refl x).zpow_left n).eq
    · rw [zpowers_le, mem_centralizer_iff]
      intro g hg
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hg
      exact (hxy.zpow_left n).symm.eq.symm
  have hy : zpowers x ⊔ zpowers y ≤ centralizer ((zpowers y : Subgroup G) : Set G) := by
    refine sup_le ?_ ?_
    · rw [zpowers_le, mem_centralizer_iff]
      intro g hg
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hg
      exact (hxy.symm.zpow_left n).symm.eq.symm
    · rw [zpowers_le, mem_centralizer_iff]
      intro g hg
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hg
      exact ((Commute.refl y).zpow_left n).eq
  have h1 : zpowers x ≤ centralizer ((zpowers x ⊔ zpowers y : Subgroup G) : Set G) :=
    le_centralizer_iff.1 hx
  have h2 : zpowers y ≤ centralizer ((zpowers x ⊔ zpowers y : Subgroup G) : Set G) :=
    le_centralizer_iff.1 hy
  intro a ha b hb
  exact ((mem_centralizer_iff.1 (sup_le h1 h2 ha)) b hb).symm

theorem diag_mem_sup_zpowers {Y : Subgroup G} {t : G} (ht : t * t = 1)
    (htN : t ∈ normalizer (Y : Set G)) {h : G} (hh : h ∈ Y ⊔ zpowers t) :
    h ∈ Y ∨ h * t ∈ Y := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hconj : ∀ y, y ∈ Y → t * y * t ∈ Y := fun y hy => by
    have := (mem_normalizer_iff.1 htN y).1 hy
    rwa [htinv] at this
  let K : Subgroup G :=
    { carrier := {g | g ∈ Y ∨ g * t ∈ Y}
      one_mem' := Or.inl Y.one_mem
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl (Y.mul_mem ha hb)
        · exact Or.inr (by simpa only [mul_assoc] using Y.mul_mem ha hb)
        · have key : a * b * t = a * t * (t * b * t) := by
            calc a * b * t = a * (t * t) * b * t := by simp only [ht, mul_one]
              _ = a * t * (t * b * t) := by group
          exact Or.inr (key ▸ Y.mul_mem ha (hconj b hb))
        · have key : a * b = a * t * (t * (b * t) * t) := by
            calc a * b = a * (t * t) * b * (t * t) := by simp only [ht, mul_one]
              _ = a * t * (t * (b * t) * t) := by group
          exact Or.inl (key ▸ Y.mul_mem ha (hconj _ hb))
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl (Y.inv_mem ha)
        · have key : a⁻¹ * t = t * (a * t)⁻¹ * t := by group
          exact Or.inr (key ▸ hconj _ (Y.inv_mem ha)) }
  have hle : Y ⊔ zpowers t ≤ K :=
    sup_le (fun y hy => Or.inl hy) (zpowers_le.2 (Or.inr (by rw [ht]; exact Y.one_mem)))
  exact hle hh

theorem mem_V_iff {t u : G} (ht : t * t = 1) (hu : u * u = 1) (htu : t * u = u * t) {y : G} :
    y ∈ zpowers t ⊔ zpowers u ↔ y = 1 ∨ y = t ∨ y = u ∨ y = t * u := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hut : u * t = t * u := htu.symm
  have e1 : t * (t * u) = u := by rw [← mul_assoc, ht, one_mul]
  have e2 : u * (t * u) = t := by rw [← mul_assoc, hut, mul_assoc, hu, mul_one]
  have e3 : t * u * t = u := by rw [mul_assoc, hut, ← mul_assoc, ht, one_mul]
  have e4 : t * u * u = t := by rw [mul_assoc, hu, mul_one]
  have e5 : t * u * (t * u) = 1 := by rw [← mul_assoc, e3, hu]
  constructor
  · intro hy
    let M : Subgroup G :=
      { carrier := {y | y = 1 ∨ y = t ∨ y = u ∨ y = t * u}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp [ht, hu, hut, e1, e2, e3, e4, e5]
        inv_mem' := by
          rintro x (rfl | rfl | rfl | rfl)
          · simp
          · simp [hti]
          · simp [hui]
          · simp [mul_inv_rev, hti, hui, hut] }
    have hle : zpowers t ⊔ zpowers u ≤ M :=
      sup_le ((zpowers_le).2 (Or.inr (Or.inl rfl))) ((zpowers_le).2 (Or.inr (Or.inr (Or.inl rfl))))
    exact hle hy
  · rintro (h | h | h | h) <;> subst h
    · exact one_mem _
    · exact mem_sup_left (mem_zpowers _)
    · exact mem_sup_right (mem_zpowers _)
    · exact mul_mem (mem_sup_left (mem_zpowers _)) (mem_sup_right (mem_zpowers _))

theorem sup_le_centralizer_sup {X₁ X₂ Y₁ Y₂ : Subgroup G}
    (h11 : X₁ ≤ centralizer (Y₁ : Set G)) (h12 : X₁ ≤ centralizer (Y₂ : Set G))
    (h21 : X₂ ≤ centralizer (Y₁ : Set G)) (h22 : X₂ ≤ centralizer (Y₂ : Set G)) :
    X₁ ⊔ X₂ ≤ centralizer ((Y₁ ⊔ Y₂ : Subgroup G) : Set G) := by
  refine sup_le ?_ ?_
  · rw [le_centralizer_iff]
    exact sup_le (le_centralizer_iff.1 h11) (le_centralizer_iff.1 h12)
  · rw [le_centralizer_iff]
    exact sup_le (le_centralizer_iff.1 h21) (le_centralizer_iff.1 h22)

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem mem_sup_zpowers_of_sq {A : Subgroup G} {y : G} (hy : y * y = 1)
    (hA : ∀ a ∈ A, y * a * y⁻¹ ∈ A) {x : G} (hx : x ∈ A ⊔ zpowers y) :
    x ∈ A ∨ ∃ a ∈ A, x = a * y := by
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have h2 : y ^ 2 = 1 := by rw [sq]; exact hy
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have : y ^ (m + m) = 1 := by rw [← two_mul, zpow_mul]; simp [h2]
        rw [this]; exact A.one_mem
      · right
        refine ⟨1, A.one_mem, ?_⟩
        have : y ^ (2 * m + 1) = y := by rw [zpow_add, zpow_mul]; simp [h2]
        rw [this]; group
  | one => exact Or.inl A.one_mem
  | mul x z _ _ hx hz =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · rcases hz with hz | ⟨b, hb, rfl⟩
      · exact Or.inl (A.mul_mem hx hz)
      · exact Or.inr ⟨x * b, A.mul_mem hx hb, by group⟩
    · rcases hz with hz | ⟨b, hb, rfl⟩
      · refine Or.inr ⟨a * (y * z * y⁻¹), A.mul_mem ha (hA z hz), ?_⟩
        group
      · left
        have : a * y * (b * y) = a * (y * b * y⁻¹) * (y * y) := by group
        rw [this, hy, mul_one]
        exact A.mul_mem ha (hA b hb)
  | inv x _ hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact Or.inl (A.inv_mem hx)
    · refine Or.inr ⟨y * a⁻¹ * y⁻¹, hA _ (A.inv_mem ha), ?_⟩
      calc (a * y)⁻¹ = y⁻¹ * a⁻¹ := mul_inv_rev _ _
        _ = y * a⁻¹ := by rw [hyinv]
        _ = (y * a⁻¹ * y⁻¹) * y := by group

end

section

open Subgroup
variable {G : Type*} [Group G] {t : G}

theorem t_mem_sup {X : Subgroup G} : t ∈ X ⊔ zpowers t := mem_sup_right (mem_zpowers t)

end

section

open Subgroup
variable {G : Type} [Group G]

theorem centralizer_sup_zpowers (S : Subgroup G) (x : G) :
    centralizer ((S ⊔ zpowers x : Subgroup G) : Set G) =
      centralizer (S : Set G) ⊓ centralizer ({x} : Set G) := by
  have h : (S ⊔ zpowers x : Subgroup G) = Subgroup.closure ((S : Set G) ∪ {x}) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← zpowers_eq_closure]
  rw [h, Subgroup.centralizer_closure]
  ext z
  simp [Subgroup.mem_centralizer_iff, and_comm]

theorem centralizer_zpowers_sup (t z : G) :
    centralizer ((zpowers t ⊔ zpowers z : Subgroup G) : Set G) =
      centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G) := by
  have h : (zpowers t ⊔ zpowers z : Subgroup G) = Subgroup.closure ({t, z} : Set G) := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
    rfl
  rw [h, Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_inf, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

theorem exists_mul_of_mem_sup_zpowers {K : Subgroup G} {t : G} (ht : t * t = 1)
    (hn : ∀ x ∈ K, t * x * t⁻¹ ∈ K) {y : G} (hy : y ∈ K ⊔ Subgroup.zpowers t) :
    ∃ k ∈ K, y = k ∨ y = k * t := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hn' : ∀ x ∈ K, t⁻¹ * x * t ∈ K := fun x hx => by
    rw [hti]; have := hn x hx; rwa [hti] at this
  let P : Subgroup G :=
    { carrier := {y | ∃ k ∈ K, y = k ∨ y = k * t}
      one_mem' := ⟨1, K.one_mem, Or.inl rfl⟩
      mul_mem' := by
        rintro a b ⟨k₁, hk₁, h₁ | h₁⟩ ⟨k₂, hk₂, h₂ | h₂⟩
        · exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, Or.inl (by rw [h₁, h₂])⟩
        · exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, Or.inr (by rw [h₁, h₂]; group)⟩
        · refine ⟨k₁ * (t * k₂ * t⁻¹), K.mul_mem hk₁ (hn k₂ hk₂), Or.inr ?_⟩
          rw [h₁, h₂]; group
        · refine ⟨k₁ * (t * k₂ * t⁻¹), K.mul_mem hk₁ (hn k₂ hk₂), Or.inl ?_⟩
          rw [h₁, h₂]
          calc k₁ * t * (k₂ * t) = k₁ * (t * k₂ * t⁻¹) * (t * t) := by group
            _ = k₁ * (t * k₂ * t⁻¹) := by rw [ht, mul_one]
      inv_mem' := by
        rintro a ⟨k, hk, h | h⟩
        · exact ⟨k⁻¹, K.inv_mem hk, Or.inl (by rw [h])⟩
        · refine ⟨t * k⁻¹ * t⁻¹, hn _ (K.inv_mem hk), Or.inr ?_⟩
          rw [h]
          calc (k * t)⁻¹ = t⁻¹ * k⁻¹ := by group
            _ = t * k⁻¹ := by rw [hti]
            _ = t * k⁻¹ * t⁻¹ * t := by group }
  have hle : K ⊔ Subgroup.zpowers t ≤ P := by
    refine sup_le (fun x hx => ⟨x, hx, Or.inl rfl⟩) ?_
    rw [Subgroup.zpowers_le]
    exact ⟨1, K.one_mem, Or.inr (by rw [one_mul])⟩
  exact hle hy

theorem kl_sup_zpowers_mul {K : Subgroup G} {x m : G} (hm : m ∈ K) :
    K ⊔ zpowers (x * m) = K ⊔ zpowers x := by
  apply le_antisymm
  · exact sup_le le_sup_left
      (zpowers_le.2 (mul_mem (mem_sup_right (mem_zpowers x)) (mem_sup_left hm)))
  · refine sup_le le_sup_left (zpowers_le.2 ?_)
    have h1 : x * m * m⁻¹ ∈ K ⊔ zpowers (x * m) :=
      mul_mem (mem_sup_right (mem_zpowers _)) (mem_sup_left (inv_mem hm))
    simpa using h1

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_mul_of_mem_E {A R E : Subgroup G} (hRA : R ≤ centralizer (A : Set G))
    (hRE : R ≤ E) (hEAR : E ≤ A ⊔ R) {e : G} (he : e ∈ E) :
    ∃ a ∈ E ⊓ A, ∃ r ∈ R, e = a * r := by
  have he' : e ∈ ((A ⊔ R : Subgroup G) : Set G) := hEAR he
  rw [coe_mul_of_right_le_normalizer_left A R
    (hRA.trans (Subgroup.centralizer_le_normalizer _))] at he'
  obtain ⟨a, ha, r, hr, rfl⟩ := he'
  refine ⟨a, ⟨?_, ha⟩, r, hr, rfl⟩
  have := E.mul_mem he (E.inv_mem (hRE hr))
  rwa [mul_inv_cancel_right] at this

omit [Finite G] in
theorem mem_centralizer_sup {Z Z' : Subgroup G} {g : G} (h : g ∈ centralizer (Z : Set G))
    (h' : g ∈ centralizer (Z' : Set G)) : g ∈ centralizer ((Z ⊔ Z' : Subgroup G) : Set G) := by
  have : zpowers g ≤ centralizer ((Z ⊔ Z' : Subgroup G) : Set G) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp ((zpowers_le).mpr h))
      (le_centralizer_iff.mp ((zpowers_le).mpr h')))
  exact this (mem_zpowers g)

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem exists_zpow_mul_zpow_of_mem_sup {z w x : X} (h : Commute z w)
    (hx : x ∈ zpowers z ⊔ zpowers w) : ∃ a b : ℤ, x = z ^ a * w ^ b := by
  let S : Subgroup X :=
    { carrier := {y | ∃ a b : ℤ, y = z ^ a * w ^ b}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        refine ⟨a + a', b + b', ?_⟩
        calc z ^ a * w ^ b * (z ^ a' * w ^ b') = z ^ a * (w ^ b * z ^ a') * w ^ b' := by
              simp only [mul_assoc]
          _ = z ^ a * (z ^ a' * w ^ b) * w ^ b' := by rw [← (h.zpow_zpow a' b).eq]
          _ = z ^ (a + a') * w ^ (b + b') := by rw [zpow_add, zpow_add]; simp only [mul_assoc]
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        refine ⟨-a, -b, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
        exact (h.zpow_zpow (-a) (-b)).eq.symm }
  have hle : zpowers z ⊔ zpowers w ≤ S :=
    sup_le (zpowers_le.2 ⟨1, 0, by simp⟩) (zpowers_le.2 ⟨0, 1, by simp⟩)
  exact hle hx

end

section

open Subgroup
variable {X : Type} [Group X]

theorem comm_sup {a b : X} (hab : a * b = b * a) :
    ∀ u ∈ zpowers a ⊔ zpowers b, ∀ v ∈ zpowers a ⊔ zpowers b, u * v = v * u := by
  have hC : zpowers a ⊔ zpowers b ≤ centralizer ({a, b} : Set X) := by
    refine sup_le (zpowers_le.mpr ?_) (zpowers_le.mpr ?_)
    · rw [mem_centralizer_iff]
      intro h hh
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl
      · rfl
      · exact hab.symm
    · rw [mem_centralizer_iff]
      intro h hh
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl
      · exact hab
      · rfl
  intro u hu v hv
  have hu' : ∀ h ∈ ({a, b} : Set X), h * u = u * h := mem_centralizer_iff.mp (hC hu)
  have hD : zpowers a ⊔ zpowers b ≤ centralizer ({u} : Set X) := by
    refine sup_le (zpowers_le.mpr ?_) (zpowers_le.mpr ?_)
    · rw [mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact (hu' a (by simp)).symm
    · rw [mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact (hu' b (by simp)).symm
  exact mem_centralizer_iff.mp (hD hv) u (Set.mem_singleton u)

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem kl_mem_B_or {Q : Subgroup X} {u : X} (hu2 : u * u = 1)
    (hcomm : ∀ q ∈ Q, q * u = u * q) {x : X} (hx : x ∈ Q ⊔ zpowers u) : x ∈ Q ∨ x * u ∈ Q := by
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu2
  have hc : ∀ y : X, y * u ∈ Q → y * u = u * y := by
    intro y hy
    have h1 := hcomm _ hy
    calc y * u = y * u * u * u⁻¹ := by group
      _ = u * (y * u) * u⁻¹ := by rw [h1]
      _ = u * y * (u * u⁻¹) := by group
      _ = u * y := by rw [mul_inv_cancel, mul_one]
  let H : Subgroup X :=
    { carrier := {y | y ∈ Q ∨ y * u ∈ Q}
      one_mem' := Or.inl Q.one_mem
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl (Q.mul_mem ha hb)
        · exact Or.inr (by rw [mul_assoc]; exact Q.mul_mem ha hb)
        · refine Or.inr ?_
          have : a * b * u = a * u * b := by
            rw [mul_assoc, hcomm b hb, ← mul_assoc]
          rw [this]
          exact Q.mul_mem ha hb
        · refine Or.inl ?_
          have : a * b = a * u * (b * u) := by
            calc a * b = a * (u * u) * b := by rw [hu2, mul_one]
              _ = a * u * (u * b) := by group
              _ = a * u * (b * u) := by rw [hc b hb]
          rw [this]
          exact Q.mul_mem ha hb
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl (Q.inv_mem ha)
        · refine Or.inr ?_
          have : a⁻¹ * u = (a * u)⁻¹ := by
            rw [mul_inv_rev, hui]
            have h1 := hc a ha
            calc a⁻¹ * u = a⁻¹ * (a * u) * a⁻¹ := by
                  rw [h1]; group
              _ = u * a⁻¹ := by group
          rw [this]
          exact Q.inv_mem ha }
  have hle : Q ⊔ zpowers u ≤ H := by
    refine sup_le (fun q hq => Or.inl hq) ?_
    rw [Subgroup.zpowers_le]
    exact Or.inr (by rw [hu2]; exact Q.one_mem)
  exact hle hx

omit [Finite X] in
theorem mem_or_mul_mem_of_mem_sup {N : Subgroup X} {t : X} (ht2 : t * t = 1)
    (htN : t ∈ normalizer (N : Set X)) {x : X} (hx : x ∈ N ⊔ zpowers t) : x ∈ N ∨ x * t ∈ N := by
  have hle : zpowers t ≤ normalizer (N : Set X) := Subgroup.zpowers_le.mpr htN
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N (zpowers t) hle] at hx
  obtain ⟨n, hn, k, hk, hnk⟩ := hx
  have hx' : x = n * k := hnk.symm
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  have ht2' : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht2]
  rw [hx']
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' j
  · left
    rw [hm, zpow_mul, ht2', one_zpow, mul_one]
    exact hn
  · right
    rw [hm, zpow_add_one, zpow_mul, ht2', one_zpow, one_mul, mul_assoc, ht2, mul_one]
    exact hn

omit [Finite X] in
theorem mem_sup_cases {D : Subgroup X} {t : X} (ht : t * t = 1)
    (hnorm : ∀ x ∈ D, t * x * t⁻¹ ∈ D) {u : X} (hu : u ∈ D ⊔ Subgroup.zpowers t) :
    u ∈ D ∨ u * t ∈ D := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have k1 : ∀ w ∈ D, t⁻¹ * w * t ∈ D := fun w hw => by
    have := hnorm w hw
    rw [hti] at this ⊢
    exact this
  have k2 : ∀ w ∈ D, t⁻¹ * w * t⁻¹ ∈ D := fun w hw => by
    have := hnorm w hw
    rw [hti] at this ⊢
    exact this
  have k3 : ∀ w ∈ D, t * w * t ∈ D := fun w hw => by
    have := hnorm w hw
    rw [hti] at this
    exact this
  let S : Subgroup X :=
    { carrier := {x | x ∈ D ∨ x * t ∈ D}
      one_mem' := Or.inl D.one_mem
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · exact Or.inl (D.mul_mem hx hy)
        · refine Or.inr ?_
          have : x * y * t = x * (y * t) := by group
          rw [this]
          exact D.mul_mem hx hy
        · refine Or.inr ?_
          have : x * y * t = (x * t) * (t⁻¹ * y * t) := by group
          rw [this]
          exact D.mul_mem hx (k1 y hy)
        · refine Or.inl ?_
          have : x * y = (x * t) * (t⁻¹ * (y * t) * t⁻¹) := by group
          rw [this]
          exact D.mul_mem hx (k2 _ hy)
      inv_mem' := by
        rintro x (hx | hx)
        · exact Or.inl (D.inv_mem hx)
        · refine Or.inr ?_
          have : x⁻¹ * t = t * (x * t)⁻¹ * t := by group
          change x⁻¹ * t ∈ D
          rw [this]
          exact k3 _ (D.inv_mem hx) }
  have hDS : D ≤ S := fun x hx => Or.inl hx
  have htS : Subgroup.zpowers t ≤ S :=
    (Subgroup.zpowers_le).mpr (Or.inr (by rw [ht]; exact D.one_mem))
  exact sup_le hDS htS hu

end

section

open Subgroup
variable {X : Type} [Group X] {F : Subgroup X}

theorem exists_mem_mul_centralizer {τ : X} (hτ : τ ∈ F ⊔ centralizer (F : Set X)) :
    ∃ f ∈ F, f⁻¹ * τ ∈ centralizer (F : Set X) := by
  let S₁ : Subgroup X :=
    { carrier := {x | ∃ f ∈ F, f⁻¹ * x ∈ centralizer (F : Set X)}
      mul_mem' := by
        rintro x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩
        refine ⟨f * g, mul_mem hf hg, ?_⟩
        have e : (f * g)⁻¹ * (x * y) = (g⁻¹ * (f⁻¹ * x) * g) * (g⁻¹ * y) := by group
        rw [e]
        refine mul_mem ?_ hgy
        have h1 := mem_centralizer_iff.mp hfx g hg
        rw [show g⁻¹ * (f⁻¹ * x) * g = f⁻¹ * x by rw [mul_assoc, ← h1]; group]
        exact hfx
      one_mem' := ⟨1, one_mem _, by rw [inv_one, one_mul]; exact one_mem _⟩
      inv_mem' := by
        rintro x ⟨f, hf, hfx⟩
        refine ⟨f⁻¹, inv_mem hf, ?_⟩
        have h3 := mem_centralizer_iff.mp (inv_mem hfx) f⁻¹ (inv_mem hf)
        have e : f⁻¹⁻¹ * x⁻¹ = f * (f⁻¹ * x)⁻¹ * f⁻¹ := by group
        rw [e]
        have h2 : f * (f⁻¹ * x)⁻¹ * f⁻¹ = (f⁻¹ * x)⁻¹ := by
          calc f * (f⁻¹ * x)⁻¹ * f⁻¹ = f * ((f⁻¹ * x)⁻¹ * f⁻¹) := by group
            _ = f * (f⁻¹ * (f⁻¹ * x)⁻¹) := by rw [h3]
            _ = (f⁻¹ * x)⁻¹ := by group
        rw [h2]
        exact inv_mem hfx }
  have hle : F ⊔ centralizer (F : Set X) ≤ S₁ :=
    sup_le (fun f hf => ⟨f, hf, by rw [inv_mul_cancel]; exact one_mem _⟩)
      (fun c hc => ⟨1, one_mem _, by rw [inv_one, one_mul]; exact hc⟩)
  exact hle hτ

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem sec126_mem_sup_zpowers {L : Subgroup Y} {t : Y} (ht : t ∈ normalizer (L : Set Y)) (ht2 : t * t = 1)
    {x : Y} (hx : x ∈ L ⊔ zpowers t) : x ∈ L ∨ ∃ n ∈ L, x = n * t := by
  have hnorm : zpowers t ≤ normalizer (L : Set Y) := by rwa [zpowers_le]
  have hx' : x ∈ ((L ⊔ zpowers t : Subgroup Y) : Set Y) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm] at hx'
  obtain ⟨h, hh, _, ⟨k, rfl⟩, rfl⟩ := hx'
  have hsq : t ^ 2 = 1 := by rw [pow_two]; exact ht2
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    show h * t ^ (2 * m) ∈ L
    rw [zpow_mul, zpow_two, ht2]
    simpa using hh
  · right
    refine ⟨h, hh, ?_⟩
    show h * t ^ (2 * m + 1) = h * t
    rw [zpow_add, zpow_mul, zpow_one, zpow_two, ht2]
    simp

end

section

open Subgroup
variable {Γ : Type*} [Group Γ]

theorem mem_sup_zpowers_of_sq_one {K : Subgroup Γ} {t : Γ} (ht2 : t * t = 1)
    (htN : ∀ k ∈ K, t * k * t⁻¹ ∈ K) {x : Γ} :
    x ∈ K ⊔ zpowers t ↔ x ∈ K ∨ ∃ k ∈ K, x = k * t := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  constructor
  · intro hx
    let T : Subgroup Γ :=
      { carrier := {x | x ∈ K ∨ ∃ k ∈ K, x = k * t}
        mul_mem' := by
          rintro a b (ha | ⟨k₁, hk₁, rfl⟩) (hb | ⟨k₂, hk₂, rfl⟩)
          · exact Or.inl (K.mul_mem ha hb)
          · exact Or.inr ⟨a * k₂, K.mul_mem ha hk₂, by group⟩
          · exact Or.inr ⟨k₁ * (t * b * t⁻¹), K.mul_mem hk₁ (htN b hb), by group⟩
          · refine Or.inl ?_
            have e : k₁ * t * (k₂ * t) = k₁ * (t * k₂ * t⁻¹) * (t * t) := by group
            rw [e, ht2, mul_one]
            exact K.mul_mem hk₁ (htN k₂ hk₂)
        one_mem' := Or.inl K.one_mem
        inv_mem' := by
          rintro a (ha | ⟨k, hk, rfl⟩)
          · exact Or.inl (K.inv_mem ha)
          · refine Or.inr ⟨t * k⁻¹ * t⁻¹, htN _ (K.inv_mem hk), ?_⟩
            calc (k * t)⁻¹ = t⁻¹ * k⁻¹ := mul_inv_rev k t
              _ = t * k⁻¹ := by rw [hti]
              _ = t * k⁻¹ * t⁻¹ * t := by group }
    have : K ⊔ zpowers t ≤ T :=
      sup_le (fun k hk => Or.inl hk)
        (zpowers_le.2 (Or.inr ⟨1, K.one_mem, by simp⟩))
    exact this hx
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact mem_sup_left h
    · exact mul_mem (mem_sup_left hk) (mem_sup_right (mem_zpowers t))

end

section

open Subgroup
variable {Γ : Type*} [Group Γ] [Finite Γ] {U : Subgroup Γ} {t : Γ}

omit [Finite Γ] in
theorem x_mem_E : t ∈ U ⊔ zpowers t := mem_sup_right (mem_zpowers t)

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {lam : G} {tau : G}

omit [Finite G] in
theorem E8_eq_sup : closure ({t, tau, lam} : Set G) = closure ({t, tau} : Set G) ⊔ zpowers lam := by
  rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
  tauto

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

end

section

open scoped Pointwise
variable {A : Type} [Group A]

theorem sup_inf_centralizer_eq {M₀ R V : Subgroup A}
    (hRN : R ≤ Subgroup.normalizer (M₀ : Set A)) (hRC : R ≤ Subgroup.centralizer (V : Set A))
    (hM₀C : M₀ ⊓ Subgroup.centralizer (V : Set A) ≤ V) (hVR : V ≤ R) :
    (M₀ ⊔ R) ⊓ Subgroup.centralizer (V : Set A) = R := by
  refine le_antisymm (fun x ⟨hx, hxC⟩ => ?_) (le_inf le_sup_right hRC)
  have hx' : x ∈ ((M₀ : Set A) * (R : Set A)) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left M₀ R hRN]
    exact hx
  obtain ⟨m, hm, r, hr, rfl⟩ := hx'
  have hmC : m ∈ Subgroup.centralizer (V : Set A) := by
    have : m = m * r * r⁻¹ := by group
    rw [this]
    exact (Subgroup.centralizer (V : Set A)).mul_mem hxC
      ((Subgroup.centralizer (V : Set A)).inv_mem (hRC hr))
  exact R.mul_mem (hVR (hM₀C ⟨hm, hmC⟩)) hr

end

section

open scoped Pointwise
variable {G : Type u} [Group G]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem zpowers_sup_eq (u v : G) :
    Subgroup.zpowers u ⊔ Subgroup.zpowers v = Subgroup.closure {u, v} := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
    Set.insert_eq]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_mul_zpow_of_mem_sup {U : Subgroup G} {c : G} (hcN : c ∈ Subgroup.normalizer (U : Set G))
    {x : G} (hx : x ∈ U ⊔ Subgroup.zpowers c) : ∃ u ∈ U, ∃ k : ℤ, x = u * c ^ k := by
  have hset : ((U ⊔ Subgroup.zpowers c : Subgroup G) : Set G) =
      (U : Set G) * (Subgroup.zpowers c : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left U _ (Subgroup.zpowers_le.2 hcN)
  have hx' : x ∈ ((U ⊔ Subgroup.zpowers c : Subgroup G) : Set G) := hx
  rw [hset] at hx'
  obtain ⟨u, hu, y, ⟨k, rfl⟩, rfl⟩ := hx'
  exact ⟨u, hu, k, rfl⟩

end

section

open scoped Pointwise
variable {X : Type} [Group X]

theorem isMulCommutative_sup {A B : Subgroup X} (hA : IsMulCommutative A)
    (hB : IsMulCommutative B) (hAB : A ≤ Subgroup.centralizer (B : Set X)) :
    IsMulCommutative (A ⊔ B : Subgroup X) := by
  rw [← Subgroup.le_centralizer_iff_isMulCommutative] at hA hB ⊢
  have hBA : B ≤ Subgroup.centralizer (A : Set X) := Subgroup.le_centralizer_iff.mp hAB
  refine sup_le ?_ ?_
  · rw [Subgroup.le_centralizer_iff]
    exact sup_le hA hBA
  · rw [Subgroup.le_centralizer_iff]
    exact sup_le hAB hB

end

section

open scoped Pointwise commutatorElement
variable {H : Type} [Group H]

theorem sup_centralizer_self_le_normalizer (K : Subgroup H) :
    K ⊔ Subgroup.centralizer (K : Set H) ≤ Subgroup.normalizer (K : Set H) :=
  sup_le Subgroup.le_normalizer (Subgroup.centralizer_le_normalizer _)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem mem_or_mul_mem_of_mem_sup_zpowers {K : Subgroup G} {p : G}
    (hpN : p ∈ normalizer (K : Set G)) (hp2 : p * p = 1) {x : G} (hx : x ∈ K ⊔ zpowers p) :
    x ∈ K ∨ x * p ∈ K := by
  have hpinv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp2
  have hconj : ∀ y, y ∈ K → p * y * p⁻¹ ∈ K := fun y hy => (mem_normalizer_iff.mp hpN y).mp hy
  let M : Subgroup G :=
    { carrier := {x | x ∈ K ∨ x * p ∈ K}
      one_mem' := Or.inl K.one_mem
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · exact Or.inl (K.mul_mem hx hy)
        · exact Or.inr (by rw [mul_assoc]; exact K.mul_mem hx hy)
        · right
          have h : x * y * p = x * p * (p * y * p⁻¹) := by
            rw [hpinv]
            calc x * y * p = x * (p * p) * y * p := by rw [hp2, mul_one]
              _ = x * p * (p * y * p) := by group
          rw [h]
          exact K.mul_mem hx (hconj y hy)
        · left
          have h : x * y = x * p * (p * (y * p) * p⁻¹) := by
            calc x * y = x * (p * p) * y * (p * p⁻¹) := by
                  rw [hp2, mul_one, mul_inv_cancel, mul_one]
              _ = x * p * (p * (y * p) * p⁻¹) := by group
          rw [h]
          exact K.mul_mem hx (hconj _ hy)
      inv_mem' := by
        rintro x (hx | hx)
        · exact Or.inl (K.inv_mem hx)
        · right
          have h : x⁻¹ * p = p * (x * p)⁻¹ * p⁻¹ := by rw [hpinv]; group
          rw [h]
          exact hconj _ (K.inv_mem hx) }
  have hle : K ⊔ zpowers p ≤ M :=
    sup_le (fun y hy => Or.inl hy) (zpowers_le.mpr (Or.inr (by rw [hp2]; exact K.one_mem)))
  exact hle hx

theorem mem_sup_zpowers_invol {N : Subgroup G} {x : G} (hx : x * x = 1)
    (hN : ∀ q ∈ N, x * q * x⁻¹ ∈ N) {g : G} :
    g ∈ N ⊔ zpowers x ↔ ∃ q ∈ N, g = q ∨ g = q * x := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  constructor
  · intro hg
    let S : Subgroup G :=
      { carrier := {g | ∃ q ∈ N, g = q ∨ g = q * x}
        one_mem' := ⟨1, N.one_mem, Or.inl rfl⟩
        mul_mem' := by
          intro a b ha hb
          obtain ⟨u, hu, ha | ha⟩ := ha <;> obtain ⟨w, hw, hb | hb⟩ := hb <;> rw [ha, hb]
          · exact ⟨u * w, N.mul_mem hu hw, Or.inl rfl⟩
          · exact ⟨u * w, N.mul_mem hu hw, Or.inr (by rw [mul_assoc])⟩
          · refine ⟨u * (x * w * x⁻¹), N.mul_mem hu (hN w hw), Or.inr ?_⟩
            group
          · refine ⟨u * (x * w * x⁻¹), N.mul_mem hu (hN w hw), Or.inl ?_⟩
            calc u * x * (w * x) = u * (x * w * x) := by group
              _ = u * (x * w * x⁻¹) := by rw [hxi]
        inv_mem' := by
          intro a ha
          obtain ⟨u, hu, ha | ha⟩ := ha <;> rw [ha]
          · exact ⟨u⁻¹, N.inv_mem hu, Or.inl rfl⟩
          · refine ⟨x * u⁻¹ * x⁻¹, hN _ (N.inv_mem hu), Or.inr ?_⟩
            calc (u * x)⁻¹ = x⁻¹ * u⁻¹ := by group
              _ = x * u⁻¹ := by rw [hxi]
              _ = x * u⁻¹ * x⁻¹ * x := by group }
    have hle : N ⊔ zpowers x ≤ S := by
      refine sup_le (fun v hv => ⟨v, hv, Or.inl rfl⟩) ?_
      rw [zpowers_le]
      exact ⟨1, N.one_mem, Or.inr (by simp)⟩
    exact hle hg
  · rintro ⟨q, hq, hg | hg⟩ <;> rw [hg]
    · exact Subgroup.mem_sup_left hq
    · exact (N ⊔ zpowers x).mul_mem (Subgroup.mem_sup_left hq) (Subgroup.mem_sup_right (mem_zpowers x))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem exists_mul_of_mem_sup_centralizer' {L : Subgroup G} {x : G}
    (hx : x ∈ L ⊔ Subgroup.centralizer (L : Set G)) :
    ∃ l ∈ L, ∃ z ∈ Subgroup.centralizer (L : Set G), x = l * z := by
  rw [sup_comm] at hx
  have hx' : x ∈ ((Subgroup.centralizer (L : Set G) ⊔ L : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (Subgroup.centralizer_le_normalizer (L : Set G))] at hx'
  obtain ⟨z, hz, l, hl, rfl⟩ := hx'
  refine ⟨l, hl, z, hz, ?_⟩
  exact (Subgroup.mem_centralizer_iff.mp hz l hl).symm

theorem mem_sup_iff_of_le_centralizer {T O : Subgroup G} (hTO : T ≤ centralizer (O : Set G)) {x : G}
    (hx : x ∈ T ⊔ O) : ∃ t ∈ T, ∃ o ∈ O, x = t * o ∧ t * o = o * t := by
  have hN : T ≤ normalizer (O : Set G) := hTO.trans (Subgroup.centralizer_le_normalizer _)
  have hx' : x ∈ ((T ⊔ O : Subgroup G) : Set G) := hx
  rw [coe_mul_of_left_le_normalizer_right T O hN] at hx'
  obtain ⟨t, ht, o, ho, rfl⟩ := hx'
  exact ⟨t, ht, o, ho, rfl, (mem_centralizer_iff.mp (hTO ht) o ho).symm⟩

theorem n1_mem_centralizer_sup {A B : Subgroup G} {x : G} :
    x ∈ centralizer ((A ⊔ B : Subgroup G) : Set G) ↔
      x ∈ centralizer (A : Set G) ∧ x ∈ centralizer (B : Set G) := by
  constructor
  · intro h
    exact ⟨Subgroup.centralizer_le (by exact_mod_cast (le_sup_left : A ≤ A ⊔ B)) h,
      Subgroup.centralizer_le (by exact_mod_cast (le_sup_right : B ≤ A ⊔ B)) h⟩
  · rintro ⟨hA, hB⟩
    have : A ⊔ B ≤ centralizer ({x} : Set G) := sup_le
      (fun a ha => mem_centralizer_singleton_iff.2 (mem_centralizer_iff.1 hA a ha))
      (fun b hb => mem_centralizer_singleton_iff.2 (mem_centralizer_iff.1 hB b hb))
    exact mem_centralizer_iff.2 fun g hg => mem_centralizer_singleton_iff.1 (this hg)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {y : G}

omit [Finite G] in
theorem gens_mem_sup {H : Subgroup G} {y : G} (hy2 : y * y = 1)
    (hyn : ∀ h ∈ H, y * h * y⁻¹ ∈ H) {w : G} (hw : w ∈ H ⊔ zpowers y) :
    w ∈ H ∨ ∃ q ∈ H, w = q * y := by
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
  have hle : Subgroup.zpowers y ≤ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro g
    refine ⟨fun hg => hyn g hg, fun hg => ?_⟩
    have := hyn _ hg
    have e : y * (y * g * y⁻¹) * y⁻¹ = g := by
      rw [hyinv]
      calc y * (y * g * y) * y = (y * y) * g * (y * y) := by group
        _ = g := by rw [hy2]; group
    rwa [e] at this
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left H _ hle] at hw
  obtain ⟨q, hq, w', hw', rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (SetLike.mem_coe.mp hw')
  have ht' : y ^ (2 : ℤ) = 1 := by rw [zpow_two, hy2]
  rw [zpow_eq_zpow_emod k ht']
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left
    rw [hk, zpow_zero, mul_one]
    exact hq
  · right
    rw [hk, zpow_one]
    exact ⟨q, hq, rfl⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] {x : G} {a : G} {T : Subgroup G}

theorem mem_or_eq_mul_of_mem_sup_zpowers_sq {T : Subgroup G} {a : G}
    (haT : ∀ t ∈ T, a * t * a⁻¹ ∈ T) (haT' : ∀ t ∈ T, a⁻¹ * t * a ∈ T) (haa : a * a ∈ T)
    {j : G} (hj : j ∈ T ⊔ Subgroup.zpowers a) : j ∈ T ∨ ∃ t ∈ T, j = t * a := by
  let S : Subgroup G :=
    { carrier := {x | x ∈ T ∨ ∃ t ∈ T, x = t * a}
      mul_mem' := by
        rintro _ _ (hx | ⟨t, ht, rfl⟩) (hy | ⟨t', ht', rfl⟩)
        · exact Or.inl (T.mul_mem hx hy)
        · exact Or.inr ⟨_ * t', T.mul_mem hx ht', by group⟩
        · refine Or.inr ⟨t * (a * _ * a⁻¹), T.mul_mem ht (haT _ hy), ?_⟩
          group
        · refine Or.inl ?_
          have : t * a * (t' * a) = t * (a * t' * a⁻¹) * (a * a) := by group
          rw [this]
          exact T.mul_mem (T.mul_mem ht (haT t' ht')) haa
      one_mem' := Or.inl T.one_mem
      inv_mem' := by
        rintro _ (hx | ⟨t, ht, rfl⟩)
        · exact Or.inl (T.inv_mem hx)
        · refine Or.inr ⟨(a⁻¹ * t⁻¹ * a) * (a * a)⁻¹, T.mul_mem (haT' _ (T.inv_mem ht))
            (T.inv_mem haa), ?_⟩
          group }
  have hle : T ⊔ Subgroup.zpowers a ≤ S :=
    sup_le (fun g hg => Or.inl hg) ((Subgroup.zpowers_le).2 (Or.inr ⟨1, T.one_mem, by group⟩))
  exact hle hj

end

section

open scoped commutatorElement
variable {G : Type u} [Group G]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem modelB_mem_centralizer_sup {y : G} {H K : Subgroup G} (hH : ∀ h ∈ H, h * y = y * h)
    (hK : ∀ k ∈ K, k * y = y * k) : y ∈ Subgroup.centralizer ((H ⊔ K : Subgroup G) : Set G) := by
  have hle : H ⊔ K ≤ Subgroup.centralizer ({y} : Set G) :=
    sup_le (fun h hh => Subgroup.mem_centralizer_singleton_iff.2 (hH h hh))
      (fun k hk => Subgroup.mem_centralizer_singleton_iff.2 (hK k hk))
  exact Subgroup.mem_centralizer_iff.2 fun g hg =>
    Subgroup.mem_centralizer_singleton_iff.1 (hle hg)

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem exists_mul_eq_of_mem_sup_centralizer {K : Subgroup G} {g : G}
    (hg : g ∈ K ⊔ Subgroup.centralizer (K : Set G)) :
    ∃ k ∈ K, ∃ c ∈ Subgroup.centralizer (K : Set G), k * c = g := by
  have h : g ∈ ((K ⊔ Subgroup.centralizer (K : Set G) : Subgroup G) : Set G) := hg
  rw [Subgroup.coe_mul_of_right_le_normalizer_left K _ (Subgroup.centralizer_le_normalizer _)]
    at h
  obtain ⟨k, hk, c, hc, hkc⟩ := h
  exact ⟨k, hk, c, hc, hkc⟩

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q]

theorem commutator_le_of_normalizes {T N : Subgroup Q}
    (hTN : T ≤ Subgroup.normalizer (N : Set Q)) (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    {x y : Q} (hx : x ∈ T ⊔ N) (hy : y ∈ T ⊔ N) : ⁅x, y⁆ ∈ N := by
  have hx' : x ∈ ((T ⊔ N : Subgroup Q) : Set Q) := hx
  have hy' : y ∈ ((T ⊔ N : Subgroup Q) : Set Q) := hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right T N hTN] at hx' hy'
  obtain ⟨t₁, ht₁, n₁, hn₁, rfl⟩ := hx'
  obtain ⟨t₂, ht₂, n₂, hn₂, rfl⟩ := hy'
  have hc : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N := fun t ht n hn =>
    (Subgroup.mem_normalizer_iff.1 (hTN ht) n).1 hn
  have h1 : t₁ * t₂ * t₁⁻¹ * t₂⁻¹ = 1 := by
    rw [hTc t₁ ht₁ t₂ ht₂]
    group
  have e : ⁅t₁ * n₁, t₂ * n₂⁆ = (t₁ * n₁ * t₁⁻¹) * ((t₁ * t₂) * (n₂ * n₁⁻¹) * (t₁ * t₂)⁻¹) *
      (t₁ * t₂ * t₁⁻¹ * t₂⁻¹) * (t₂ * n₂⁻¹ * t₂⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e, h1, mul_one]
  exact mul_mem (mul_mem (hc t₁ ht₁ n₁ hn₁)
    (hc _ (mul_mem ht₁ ht₂) _ (mul_mem hn₂ (inv_mem hn₁)))) (hc t₂ ht₂ _ (inv_mem hn₂))

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem commutator_mem_sup {X Y₁ Y₂ : Subgroup Γ} {x : Γ}
    (hY₁ : Y₁ ≤ Subgroup.normalizer (X : Set Γ)) (hY₂ : Y₂ ≤ Subgroup.normalizer (X : Set Γ))
    (h₁ : ∀ y ∈ Y₁, ⁅x, y⁆ ∈ X) (h₂ : ∀ y ∈ Y₂, ⁅x, y⁆ ∈ X) :
    ∀ y ∈ Y₁ ⊔ Y₂, ⁅x, y⁆ ∈ X := by
  let T : Subgroup Γ :=
    { carrier := {y | y ∈ Subgroup.normalizer (X : Set Γ) ∧ ⁅x, y⁆ ∈ X}
      one_mem' := ⟨one_mem _, by simp [commutatorElement_def]⟩
      mul_mem' := by
        rintro a b ⟨haN, ha⟩ ⟨hbN, hb⟩
        refine ⟨mul_mem haN hbN, ?_⟩
        have e : ⁅x, a * b⁆ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact mul_mem ha ((Subgroup.mem_normalizer_iff.mp haN _).mp hb)
      inv_mem' := by
        rintro a ⟨haN, ha⟩
        refine ⟨inv_mem haN, ?_⟩
        have e : ⁅x, a⁻¹⁆ = a⁻¹ * ⁅x, a⁆⁻¹ * a := by
          simp only [commutatorElement_def]
          group
        rw [e]
        have := (Subgroup.mem_normalizer_iff.mp (inv_mem haN) _).mp (inv_mem ha)
        simpa using this }
  have hle : Y₁ ⊔ Y₂ ≤ T := sup_le (fun y hy => ⟨hY₁ hy, h₁ y hy⟩) (fun y hy => ⟨hY₂ hy, h₂ y hy⟩)
  exact fun y hy => (hle hy).2

end

section

variable {G : Type*} [Group G]

end

section

variable {G : Type} [Group G]

theorem inner_of_mem_sup_centralizer {M : Subgroup G} {c : G}
    (hc : c ∈ M ⊔ Subgroup.centralizer (M : Set G)) :
    ∃ m ∈ M, ∀ x ∈ M, c * x * c⁻¹ = m * x * m⁻¹ := by
  let H : Subgroup G :=
    { carrier := {g | ∃ m ∈ M, ∀ x ∈ M, g * x * g⁻¹ = m * x * m⁻¹}
      one_mem' := ⟨1, M.one_mem, fun x _ => rfl⟩
      mul_mem' := by
        rintro g g' ⟨m, hm, hg⟩ ⟨m', hm', hg'⟩
        refine ⟨m * m', M.mul_mem hm hm', fun x hx => ?_⟩
        have h1 := hg (m' * x * m'⁻¹) (M.mul_mem (M.mul_mem hm' hx) (M.inv_mem hm'))
        have h2 := hg' x hx
        calc g * g' * x * (g * g')⁻¹ = g * (g' * x * g'⁻¹) * g⁻¹ := by group
          _ = g * (m' * x * m'⁻¹) * g⁻¹ := by rw [h2]
          _ = m * (m' * x * m'⁻¹) * m⁻¹ := h1
          _ = m * m' * x * (m * m')⁻¹ := by group
      inv_mem' := by
        rintro g ⟨m, hm, hg⟩
        refine ⟨m⁻¹, M.inv_mem hm, fun x hx => ?_⟩
        have h1 := hg (m⁻¹ * x * m) (M.mul_mem (M.mul_mem (M.inv_mem hm) hx) hm)
        have h2 : g * (m⁻¹ * x * m) * g⁻¹ = x := by
          rw [h1]
          group
        calc g⁻¹ * x * g⁻¹⁻¹ = g⁻¹ * (g * (m⁻¹ * x * m) * g⁻¹) * g := by rw [h2]; group
          _ = m⁻¹ * x * m⁻¹⁻¹ := by group }
  have hMH : M ≤ H := fun g hg => ⟨g, hg, fun x _ => rfl⟩
  have hCH : Subgroup.centralizer (M : Set G) ≤ H := by
    intro g hg
    refine ⟨1, M.one_mem, fun x hx => ?_⟩
    have := Subgroup.mem_centralizer_iff.mp hg x hx
    calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [← this]
      _ = 1 * x * 1⁻¹ := by group
  exact sup_le hMH hCH hc

theorem mem_or_of_mem_sup_zpowers {H : Subgroup G} {τ : G}
    (hτ : τ ∈ Subgroup.normalizer (H : Set G)) (hsq : τ ^ 2 ∈ H) {x : G}
    (hx : x ∈ H ⊔ Subgroup.zpowers τ) : x ∈ H ∨ x * τ⁻¹ ∈ H := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left H _
    (Subgroup.zpowers_le.mpr hτ)] at hx
  obtain ⟨a, ha, t, ht, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  have hsq' : τ ^ (2 : ℤ) ∈ H := by rwa [zpow_two, ← pow_two]
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · left
    rw [zpow_mul]
    exact H.mul_mem ha (H.zpow_mem hsq' j)
  · right
    rw [zpow_add, zpow_mul, zpow_one, mul_assoc, mul_inv_cancel_right]
    exact H.mul_mem ha (H.zpow_mem hsq' j)

end

section

variable {G : Type} [Group G] [Finite G] {c : G} {d : G}

theorem mem_normalizer_of_conj_gens {g : G}
    (hc : g * c * g⁻¹ ∈ Subgroup.zpowers c ⊔ Subgroup.zpowers d)
    (hd : g * d * g⁻¹ ∈ Subgroup.zpowers c ⊔ Subgroup.zpowers d) :
    g ∈ Subgroup.normalizer
      ((Subgroup.zpowers c ⊔ Subgroup.zpowers d : Subgroup G) : Set G) := by
  set B := Subgroup.zpowers c ⊔ Subgroup.zpowers d with hB
  have hle : B ≤ B.comap (MulAut.conj g).toMonoidHom :=
    sup_le (Subgroup.zpowers_le.mpr hc) (Subgroup.zpowers_le.mpr hd)
  exact Subgroup.mem_normalizer_fintype fun b hb => hle hb

end

section

variable {X : Type} [Group X]

theorem gen_conj {a b : X}
    (h : Subgroup.centralizer ({a} : Set X) ⊔ Subgroup.centralizer ({b} : Set X) = ⊤) (g : X) :
    Subgroup.centralizer ({g * a * g⁻¹} : Set X) ⊔
      Subgroup.centralizer ({g * b * g⁻¹} : Set X) = ⊤ := by
  have key : ∀ c : X, (Subgroup.centralizer ({c} : Set X)).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ({g * c * g⁻¹} : Set X) := by
    rintro c _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hy
    rw [Subgroup.mem_centralizer_singleton_iff]
    show g * y * g⁻¹ * (g * c * g⁻¹) = g * c * g⁻¹ * (g * y * g⁻¹)
    calc g * y * g⁻¹ * (g * c * g⁻¹) = g * (y * c) * g⁻¹ := by group
      _ = g * (c * y) * g⁻¹ := by rw [hy]
      _ = g * c * g⁻¹ * (g * y * g⁻¹) := by group
  rw [eq_top_iff]
  intro x _
  have hx : g⁻¹ * x * g ∈ Subgroup.centralizer ({a} : Set X) ⊔
      Subgroup.centralizer ({b} : Set X) := by
    rw [h]
    exact Subgroup.mem_top _
  have h1 := Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx
  rw [Subgroup.map_sup] at h1
  have h2 := sup_le_sup (key a) (key b) h1
  rwa [show (MulAut.conj g).toMonoidHom (g⁻¹ * x * g) = x by
    show g * (g⁻¹ * x * g) * g⁻¹ = x
    group] at h2

end

section

universe groupUniverse

theorem closure_cons {G : Type*} [Group G] (g : G) (l : List G) :
    Subgroup.closure {x | x ∈ g :: l} =
      Subgroup.zpowers g ⊔ Subgroup.closure {x | x ∈ l} := by
  have : {x | x ∈ g :: l} = {g} ∪ {x | x ∈ l} := by
    ext x
    simp
  rw [this, Subgroup.closure_union, Subgroup.zpowers_eq_closure]

open scoped Pointwise in
open Subgroup in
lemma closure_three_eq {X : Type*} [Group X] (a b c : X) :
    Subgroup.closure ({a, b, c} : Set X) = zpowers a ⊔ zpowers b ⊔ zpowers c := by
  rw [show ({a, b, c} : Set X) = ({a, b} : Set _) ∪ {c} by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto]
  rw [Subgroup.closure_union]
  rw [show ({a, b} : Set X) = ({a} : Set _) ∪ {b} by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]]
  rw [Subgroup.closure_union, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
    Subgroup.zpowers_eq_closure]

theorem conj_mem_sup_centralizer {Y : Type*} [Group Y] {L : Subgroup Y} {g : Y}
    (hg : g ∈ Subgroup.normalizer (L : Set Y)) {z : Y}
    (hz : z ∈ L ⊔ Subgroup.centralizer (L : Set Y)) :
    g * z * g⁻¹ ∈ L ⊔ Subgroup.centralizer (L : Set Y) := by
  have key : L ⊔ Subgroup.centralizer (L : Set Y) ≤
      (L ⊔ Subgroup.centralizer (L : Set Y)).comap (MulAut.conj g).toMonoidHom := by
    refine sup_le ?_ ?_
    · intro l hl
      exact Subgroup.mem_sup_left ((Subgroup.mem_normalizer_iff.mp hg l).mp hl)
    · intro c hc
      refine Subgroup.mem_sup_right ?_
      rw [Subgroup.mem_centralizer_iff]
      intro l hl
      have hl' : g⁻¹ * l * g ∈ L := by
        have h := (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * l * g)).mpr
        have e : g * (g⁻¹ * l * g) * g⁻¹ = l := by group
        rw [e] at h
        exact h hl
      have h := (Subgroup.mem_centralizer_iff.mp hc) _ hl'
      show l * (g * c * g⁻¹) = g * c * g⁻¹ * l
      calc l * (g * c * g⁻¹) = g * ((g⁻¹ * l * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * l * g)) * g⁻¹ := by rw [h]
        _ = g * c * g⁻¹ * l := by group
  exact key hz

theorem conj_normalizer_mem {G : Type*} [Group G] {g n a : G} {T : Subgroup G}
    (hn : n ∈ Subgroup.normalizer ((Subgroup.zpowers a ⊔ T : Subgroup G) : Set G))
    (hT : n * a * n⁻¹ ∈ T) (hne : n * a * n⁻¹ ≠ 1) :
    g * n * g⁻¹ ∈ Subgroup.normalizer ((Subgroup.zpowers (g * a * g⁻¹) ⊔
        T.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ∧
      (g * n * g⁻¹) * (g * a * g⁻¹) * (g * n * g⁻¹)⁻¹ ∈
        T.map (MulAut.conj g).toMonoidHom ∧
      (g * n * g⁻¹) * (g * a * g⁻¹) * (g * n * g⁻¹)⁻¹ ≠ 1 := by
  have hmap : ((Subgroup.zpowers a ⊔ T : Subgroup G).map (MulAut.conj g).toMonoidHom) =
      (Subgroup.zpowers (g * a * g⁻¹) ⊔ T.map (MulAut.conj g).toMonoidHom :
        Subgroup G) := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmap]
    exact Subgroup.le_normalizer_map (MulAut.conj g).toMonoidHom
      (Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)
  · have heq : (g * n * g⁻¹) * (g * a * g⁻¹) * (g * n * g⁻¹)⁻¹ =
        (MulAut.conj g) (n * a * n⁻¹) := by
      rw [MulAut.conj_apply]
      group
    rw [heq]
    exact Subgroup.mem_map.mpr ⟨n * a * n⁻¹, hT, rfl⟩
  · intro h
    apply hne
    have h' : g * (n * a * n⁻¹) * g⁻¹ = 1 := by
      calc g * (n * a * n⁻¹) * g⁻¹ =
          (g * n * g⁻¹) * (g * a * g⁻¹) * (g * n * g⁻¹)⁻¹ := by group
        _ = 1 := h
    calc n * a * n⁻¹ = g⁻¹ * (g * (n * a * n⁻¹) * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [h']
      _ = 1 := by group

open Subgroup in
theorem exists_mul_of_mem_sup_centralizer_self {K : Type} [Group K] (I : Subgroup K) {c : K}
    (hc : c ∈ I ⊔ centralizer (I : Set K)) :
    ∃ i ∈ I, ∃ d ∈ centralizer (I : Set K), c = i * d := by
  let S : Subgroup K :=
    { carrier := {x | ∃ i ∈ I, ∃ d ∈ centralizer (I : Set K), x = i * d}
      mul_mem' := by
        rintro _ _ ⟨i₁, hi₁, d₁, hd₁, rfl⟩ ⟨i₂, hi₂, d₂, hd₂, rfl⟩
        refine ⟨i₁ * i₂, I.mul_mem hi₁ hi₂, d₁ * d₂, Subgroup.mul_mem _ hd₁ hd₂, ?_⟩
        have h := (Subgroup.mem_centralizer_iff.1 hd₁) i₂ hi₂
        calc i₁ * d₁ * (i₂ * d₂) = i₁ * (d₁ * i₂) * d₂ := by group
          _ = i₁ * (i₂ * d₁) * d₂ := by rw [h]
          _ = i₁ * i₂ * (d₁ * d₂) := by group
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
      inv_mem' := by
        rintro _ ⟨i, hi, d, hd, rfl⟩
        refine ⟨i⁻¹, I.inv_mem hi, d⁻¹, Subgroup.inv_mem _ hd, ?_⟩
        have h := (Subgroup.mem_centralizer_iff.1 hd) i hi
        calc (i * d)⁻¹ = (d * i)⁻¹ := by rw [h]
          _ = i⁻¹ * d⁻¹ := by group }
  have hle : I ⊔ centralizer (I : Set K) ≤ S :=
    sup_le (fun x hx => ⟨x, hx, 1, one_mem _, (mul_one x).symm⟩)
      (fun x hx => ⟨1, one_mem _, x, hx, (one_mul x).symm⟩)
  exact hle hc

theorem mem_normalizer_sup_of_commute {G : Type*} [Group G] {g a b : G} (ha : Commute g a)
    (hb : Commute g b) :
    g ∈ Subgroup.normalizer ((Subgroup.zpowers a ⊔ Subgroup.zpowers b : Subgroup G) : Set G) := by
  have hle : Subgroup.zpowers a ⊔ Subgroup.zpowers b ≤ Subgroup.centralizer {g} :=
    sup_le (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 ha.eq.symm))
      (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 hb.eq.symm))
  exact Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun h hh =>
    Subgroup.mem_centralizer_singleton_iff.1 (hle hh))

open scoped Pointwise commutatorElement BigOperators in
/-- If `E` centralizes `F`, every element of `F ⊔ E` decomposes as `f · e`. -/
theorem mem_sup_decompose_of_centralizes {G : Type u} [Group G]
    {F E : Subgroup G} {x : G} (hx : x ∈ F ⊔ E)
    (hE : E ≤ Subgroup.centralizer (F : Set G)) :
    ∃ f ∈ F, ∃ e ∈ E, x = f * e := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hx
  · intro v hv
    rcases hv with hvF | hvE
    · exact ⟨v, hvF, 1, E.one_mem, by simp⟩
    · exact ⟨1, F.one_mem, v, hvE, by simp⟩
  · intro v hv
    rcases hv with hvF | hvE
    · exact ⟨v⁻¹, F.inv_mem hvF, 1, E.one_mem, by simp⟩
    · exact ⟨1, F.one_mem, v⁻¹, E.inv_mem hvE, by simp⟩
  · exact ⟨1, F.one_mem, 1, E.one_mem, by simp⟩
  · intro a b _ha _hb hpa hpb
    rcases hpa with ⟨f, hf, e, he, rfl⟩
    rcases hpb with ⟨f', hf', e', he', rfl⟩
    have hcomm : e * f' = f' * e :=
      ((Subgroup.mem_centralizer_iff (g := e) (s := (F : Set G))).1 (hE he) f' hf').symm
    refine ⟨f * f', F.mul_mem hf hf', e * e', E.mul_mem he he', ?_⟩
    calc
      (f * e) * (f' * e') = f * ((e * f') * e') := by simp [mul_assoc]
      _ = f * ((f' * e) * e') := by rw [hcomm]
      _ = (f * f') * (e * e') := by simp [mul_assoc]

theorem mem_sup_zpowers {G : Type*} [Group G] {S : Subgroup G} {b : G}
    (hb : b ∈ Subgroup.normalizer (S : Set G)) {x : G} (hx : x ∈ S ⊔ Subgroup.zpowers b) :
    ∃ s ∈ S, ∃ k : ℤ, x = s * b ^ k := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left S (Subgroup.zpowers b)
    ((Subgroup.zpowers_le).2 hb)] at hx
  obtain ⟨s, hs, z, hz, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact ⟨s, hs, k, rfl⟩

open scoped Pointwise in
open scoped commutatorElement in
open scoped IsMulCommutative in
/-- In a join with the subgroup generated by an involution that inverts the
first subgroup, every element is either in the subgroup or the subgroup
times the involution. -/
lemma mem_sup_zpowers_of_involution_inverts
    {G : Type u} [Group G] {U : Subgroup G} {w : G}
    (_hwU : w ∉ U) (hwsq : w * w = 1)
    (hwinv : ∀ x : G, x ∈ U → w * x * w⁻¹ = x⁻¹) {x : G} :
    x ∈ U ⊔ Subgroup.zpowers w ↔ ∃ u : G, u ∈ U ∧ (x = u ∨ x = u * w) := by
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {x | ∃ u : G, u ∈ U ∧ (x = u ∨ x = u * w)}
        one_mem' := ⟨1, U.one_mem, Or.inl rfl⟩
        mul_mem' := by
          intro a b ha hb
          rcases ha with ⟨u, hu, hu_or⟩
          rcases hb with ⟨v, hv, hv_or⟩
          rcases hu_or with heq | heq
          · rw [heq]
            rcases hv_or with heqv | heqv
            · rw [heqv]
              exact ⟨u * v, U.mul_mem hu hv, Or.inl rfl⟩
            · rw [heqv]
              exact ⟨u * v, U.mul_mem hu hv, Or.inr (by group)⟩
          · rw [heq]
            rcases hv_or with heqv | heqv
            · rw [heqv]
              have hwv : w * v * w⁻¹ = v⁻¹ := hwinv v hv
              have hstep : (u * w) * v = (u * v⁻¹) * w := by
                calc
                  (u * w) * v = u * (w * v) := by group
                  _ = u * ((w * v * w⁻¹) * w) := by group
                  _ = u * (v⁻¹ * w) := by rw [hwv]
                  _ = (u * v⁻¹) * w := by group
              exact ⟨u * v⁻¹, U.mul_mem hu (U.inv_mem hv), Or.inr (by rw [hstep])⟩
            · rw [heqv]
              have hwv : w * v * w⁻¹ = v⁻¹ := hwinv v hv
              have hstep : (u * w) * (v * w) = u * v⁻¹ := by
                calc
                  (u * w) * (v * w) = u * (w * v) * w := by group
                  _ = u * ((w * v * w⁻¹) * w) * w := by group
                  _ = u * (v⁻¹ * w) * w := by rw [hwv]
                  _ = u * v⁻¹ := by
                    calc
                      u * (v⁻¹ * w) * w = u * v⁻¹ * (w * w) := by group
                      _ = u * v⁻¹ := by simp [hwsq]
              exact ⟨u * v⁻¹, U.mul_mem hu (U.inv_mem hv), Or.inl (by rw [hstep])⟩
        inv_mem' := by
          intro a ha
          rcases ha with ⟨u, hu, hu_or⟩
          rcases hu_or with heq | heq
          · rw [heq]
            exact ⟨u⁻¹, U.inv_mem hu, Or.inl (by simp)⟩
          · rw [heq]
            have hwinvu : w * u⁻¹ * w⁻¹ = u := by
              simpa using hwinv (u⁻¹) (U.inv_mem hu)
            have hstep : (u * w)⁻¹ = u * w := by
              calc
                (u * w)⁻¹ = w⁻¹ * u⁻¹ := by simp
                _ = w * u⁻¹ := by rw [inv_eq_of_mul_eq_one_right hwsq]
                _ = (w * u⁻¹ * w⁻¹) * w := by group
                _ = u * w := by rw [hwinvu]
            exact ⟨u, hu, Or.inr (by rw [hstep])⟩ }
    have hUS : U ≤ S := by
      intro x hx
      exact ⟨x, hx, Or.inl rfl⟩
    have hwS : Subgroup.zpowers w ≤ S := by
      rw [Subgroup.zpowers_le]
      exact ⟨1, U.one_mem, Or.inr (by simp)⟩
    exact (sup_le hUS hwS) hx
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact Subgroup.mem_sup_left hu
    · exact Subgroup.mul_mem_sup hu (Subgroup.mem_zpowers w)

theorem s1611e3_exists_zpow_mul_zpow_of_mem_sup {A : Type} [Group A] {b d x : A}
    (hbd : Commute b d) (hx : x ∈ Subgroup.zpowers b ⊔ Subgroup.zpowers d) :
    ∃ i j : ℤ, x = b ^ i * d ^ j := by
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨i, 0, by rw [zpow_zero, mul_one]⟩
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨0, j, by rw [zpow_zero, one_mul]⟩
  | one => exact ⟨0, 0, by rw [zpow_zero, zpow_zero, mul_one]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨i, j, rfl⟩ := ihx
    obtain ⟨k, l, rfl⟩ := ihy
    refine ⟨i + k, j + l, ?_⟩
    calc b ^ i * d ^ j * (b ^ k * d ^ l) = b ^ i * (d ^ j * b ^ k) * d ^ l := by
          simp only [mul_assoc]
      _ = b ^ i * (b ^ k * d ^ j) * d ^ l := by rw [(hbd.symm.zpow_zpow j k).eq]
      _ = b ^ (i + k) * d ^ (j + l) := by rw [zpow_add, zpow_add]; simp only [mul_assoc]
  | inv x _ ih =>
    obtain ⟨i, j, rfl⟩ := ih
    refine ⟨-i, -j, ?_⟩
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
    exact (hbd.symm.zpow_zpow (-j) (-i)).eq

open Subgroup in
theorem sec68_mem_sup {G : Type} [Group G] {t : G} {B : Subgroup G} (ht2 : t * t = 1)
    (hcomm : ∀ b ∈ B, b * t = t * b) {y : G} (hy : y ∈ (zpowers t ⊔ B : Subgroup G)) :
    y ∈ B ∨ ∃ b ∈ B, y = t * b := by
  let S : Subgroup G :=
    { carrier := {y | y ∈ B ∨ ∃ b ∈ B, y = t * b}
      one_mem' := Or.inl B.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨a', ha', rfl⟩) (hb | ⟨b', hb', rfl⟩)
        · exact Or.inl (B.mul_mem ha hb)
        · exact Or.inr ⟨a * b', B.mul_mem ha hb',
            by rw [← mul_assoc a t, hcomm a ha]; group⟩
        · exact Or.inr ⟨a' * b, B.mul_mem ha' hb, by group⟩
        · refine Or.inl ?_
          rw [show (t * a') * (t * b') = a' * b' by
            calc (t * a') * (t * b') = (t * (a' * t)) * b' := by group
              _ = (t * (t * a')) * b' := by rw [hcomm a' ha']
              _ = (t * t) * (a' * b') := by group
              _ = a' * b' := by rw [ht2, one_mul]]
          exact B.mul_mem ha' hb'
      inv_mem' := by
        rintro a (ha | ⟨a', ha', rfl⟩)
        · exact Or.inl (B.inv_mem ha)
        · refine Or.inr ⟨a'⁻¹, B.inv_mem ha', ?_⟩
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ht2, hcomm a'⁻¹ (B.inv_mem ha')] }
  have hle : (zpowers t ⊔ B : Subgroup G) ≤ S := by
    refine sup_le ?_ ?_
    · rw [zpowers_le]
      exact Or.inr ⟨1, B.one_mem, (mul_one t).symm⟩
    · intro b hb
      exact Or.inl hb
  exact hle hy

theorem sup_closure_insert {G : Type*} [Group G] (K : Subgroup G) (a : G) (t : Set G) :
    K ⊔ Subgroup.closure (insert a t) = (K ⊔ Subgroup.closure t) ⊔ Subgroup.zpowers a := by
  rw [Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure a,
    sup_comm (Subgroup.closure {a}) (Subgroup.closure t), ← sup_assoc]

theorem w16g_centralizer_sup {W : Type} [CommGroup W]
    (L L' : Subgroup (MulAut W)) :
    Subgroup.centralizer ((L ⊔ L' : Subgroup (MulAut W)) : Set (MulAut W)) =
      Subgroup.centralizer (L : Set (MulAut W)) ⊓
        Subgroup.centralizer (L' : Set (MulAut W)) := by
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Subgroup.mem_sup_left ha),
      fun b hb => h b (Subgroup.mem_sup_right hb)⟩
  · rintro ⟨h1, h2⟩
    have hL1 : L ≤ Subgroup.centralizer ({x} : Set (MulAut W)) :=
      fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (h1 a ha)
    have hL2 : L' ≤ Subgroup.centralizer ({x} : Set (MulAut W)) :=
      fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (h2 a ha)
    have hsup : L ⊔ L' ≤ Subgroup.centralizer ({x} : Set (MulAut W)) := sup_le hL1 hL2
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mp (hsup hy)

theorem xi91_isMulCommutative_sup_of_le_centralizer
    {Q : Type*} [Group Q] {A B : Subgroup Q}
    (hAcomm : IsMulCommutative A) (hBcomm : IsMulCommutative B)
    (hBcentral : B ≤ Subgroup.centralizer (A : Set Q)) :
    IsMulCommutative (A ⊔ B : Subgroup Q) := by
  rw [Subgroup.sup_eq_closure]
  apply Subgroup.isMulCommutative_closure
  intro x hx y hy _
  rcases hx with hxA | hxB
  · rcases hy with hyA | hyB
    · exact setLike_mul_comm (s := A) hxA hyA
    · exact Subgroup.mem_centralizer_iff.mp (hBcentral hyB) x hxA
  · rcases hy with hyA | hyB
    · exact (Subgroup.mem_centralizer_iff.mp (hBcentral hxB) y hyA).symm
    · exact setLike_mul_comm (s := B) hxB hyB

theorem y5_mem_sup_zpowers_normal {H : Type*} [Group H] {c : H} {Z : Subgroup H}
    (hZ : Subgroup.zpowers c ⊔ Z ≤ Subgroup.normalizer (Z : Set H)) {x : H}
    (hx : x ∈ Subgroup.zpowers c ⊔ Z) :
    ∃ k : ℤ, ∃ z ∈ Z, c ^ k * z = x := by
  let L : Subgroup H := Subgroup.zpowers c ⊔ Z
  have : (Z.subgroupOf L).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hZ
  have htop : (⊤ : Subgroup ↥L) = (Subgroup.zpowers c).subgroupOf L ⊔ Z.subgroupOf L := by
    rw [← Subgroup.subgroupOf_sup (show Subgroup.zpowers c ≤ L from le_sup_left)
      (show Z ≤ L from le_sup_right), Subgroup.subgroupOf_self]
  have hxtop : (⟨x, hx⟩ : ↥L) ∈ (⊤ : Subgroup ↥L) := trivial
  rw [htop] at hxtop
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (Subgroup.mem_sup_of_normal_right (s := (Subgroup.zpowers c).subgroupOf L)
      (t := Z.subgroupOf L) (x := (⟨x, hx⟩ : ↥L))).mp hxtop
  have hy' : (y : H) ∈ Subgroup.zpowers c := hy
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy'
  refine ⟨k, (z : H), hz, ?_⟩
  rw [hk]
  exact congrArg Subtype.val hyz

section

open Subgroup
variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem sixH_h4_sup_cases {K : Subgroup G} {g : G} (hg2 : g * g = 1)
    (hn : g ∈ normalizer (K : Set G)) {h : G} (hh : h ∈ K ⊔ zpowers g) :
    h ∈ K ∨ ∃ k ∈ K, h = k * g := by
  have hzN : zpowers g ≤ normalizer (K : Set G) := zpowers_le.2 hn
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left K _ hzN] at hh
  obtain ⟨k, hk, m, hm, rfl⟩ := Set.mem_mul.mp hh
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hm
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, hg2, one_zpow, mul_one]
    exact hk
  · right
    exact ⟨k, hk, by rw [zpow_add_one, zpow_mul, zpow_two, hg2, one_zpow, one_mul]⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inf_centralizer_sup_eq_of_le_centralizer {E X C : Subgroup G}
    (hEC : E ≤ Subgroup.centralizer (C : Set G)) :
    E ⊓ Subgroup.centralizer ((X ⊔ C : Subgroup G) : Set G) =
      E ⊓ Subgroup.centralizer (X : Set G) := by
  refine le_antisymm ?_ ?_
  · exact inf_le_inf_left E (Subgroup.centralizer_le
      (SetLike.coe_subset_coe.mpr (le_sup_left : X ≤ X ⊔ C)))
  · intro x hx
    rw [Subgroup.mem_inf] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hcl : (X ⊔ C : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
      refine sup_le ?_ ?_
      · intro y hy
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact Subgroup.mem_centralizer_iff.mp hx.2 y hy
      · intro z hz
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact Subgroup.mem_centralizer_iff.mp (hEC hx.1) z hz
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      Subgroup.mem_centralizer_singleton_iff.mp (hcl hy)

omit [Finite G] in
theorem r10a11_mem_sup {x z b : G} (hxz : x * z = z * x)
    (hb : b ∈ zpowers x ⊔ zpowers z) : ∃ j i : ℤ, b = x ^ j * z ^ i := by
  have hxz' : Commute x z := hxz
  have hc : ∀ j i : ℤ, Commute (x ^ j) (z ^ i) := fun j i => hxz'.zpow_zpow j i
  have hmul : ∀ j i j' i' : ℤ,
      x ^ j * z ^ i * (x ^ j' * z ^ i') = x ^ (j + j') * z ^ (i + i') := by
    intro j i j' i'
    have hc' : z ^ i * x ^ j' = x ^ j' * z ^ i := (hc j' i).symm.eq
    calc x ^ j * z ^ i * (x ^ j' * z ^ i')
        = x ^ j * (z ^ i * x ^ j') * z ^ i' := by simp only [mul_assoc]
      _ = x ^ j * (x ^ j' * z ^ i) * z ^ i' := by rw [hc']
      _ = x ^ (j + j') * z ^ (i + i') := by simp only [zpow_add, mul_assoc]
  have hinv : ∀ j i : ℤ, (x ^ j * z ^ i)⁻¹ = x ^ (-j) * z ^ (-i) := by
    intro j i
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
    exact (hc (-j) (-i)).eq.symm
  let M : Subgroup G :=
    { carrier := {b | ∃ j i : ℤ, b = x ^ j * z ^ i}
      mul_mem' := by
        rintro _ _ ⟨j, i, rfl⟩ ⟨j', i', rfl⟩
        exact ⟨j + j', i + i', hmul j i j' i'⟩
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨j, i, rfl⟩
        exact ⟨-j, -i, hinv j i⟩ }
  have hxM : zpowers x ≤ M := by
    rw [Subgroup.zpowers_le]
    show ∃ j i : ℤ, x = x ^ j * z ^ i
    exact ⟨1, 0, by simp⟩
  have hzM : zpowers z ≤ M := by
    rw [Subgroup.zpowers_le]
    show ∃ j i : ℤ, z = x ^ j * z ^ i
    exact ⟨0, 1, by simp⟩
  exact (sup_le hxM hzM) hb

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {t₁ : Y} {t₂ : Y}

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] {s : ℕ}

theorem mem_centralizer_sup_zpowers {Q : Subgroup G} {s u : G}
    (hQcent : Q ≤ Subgroup.centralizer ({u} : Set G)) (hfix : s * u * s⁻¹ = u) :
    u ∈ Subgroup.centralizer (Q ⊔ Subgroup.zpowers s : Subgroup G) := by
  have hs : s ∈ Subgroup.centralizer ({u} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc s * u = (s * u * s⁻¹) * s := by group
      _ = u * s := by rw [hfix]
  have hle : Q ⊔ Subgroup.zpowers s ≤ Subgroup.centralizer ({u} : Set G) :=
    sup_le hQcent (Subgroup.zpowers_le.mpr hs)
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle ha)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma mem_sup_zpowers_of_le_normalizer {V : Subgroup G} {g x : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) (hx : x ∈ V ⊔ Subgroup.zpowers g) :
    ∃ v ∈ V, ∃ i : ℤ, x = v * g ^ i := by
  let M : Subgroup G := V ⊔ Subgroup.zpowers g
  have hnorm : M ≤ Subgroup.normalizer (V : Set G) :=
    sup_le (Subgroup.le_normalizer (H := V)) (Subgroup.zpowers_le.mpr hg)
  have : (V.subgroupOf M).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have htop : (⊤ : Subgroup ↥M) =
      (V.subgroupOf M) ⊔ (Subgroup.zpowers g).subgroupOf M := by
    rw [← Subgroup.subgroupOf_sup (show V ≤ M from le_sup_left)
      (show Subgroup.zpowers g ≤ M from le_sup_right), Subgroup.subgroupOf_self]
  have hxM : (⟨x, hx⟩ : ↥M) ∈ (⊤ : Subgroup ↥M) := Subgroup.mem_top _
  rw [htop] at hxM
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (Subgroup.mem_sup_of_normal_left (s := V.subgroupOf M)
      (t := (Subgroup.zpowers g).subgroupOf M) (x := (⟨x, hx⟩ : ↥M))).mp hxM
  have hy' : (y : G) ∈ V := hy
  have hz' : (z : G) ∈ Subgroup.zpowers g := hz
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hz'
  refine ⟨(y : G), hy', i, ?_⟩
  rw [hi]
  exact (congrArg Subtype.val hyz).symm

omit [Finite G] in
lemma y6b_mem_sup_invol {K : Subgroup G} {u : G} (hu : u * u = 1)
    (hK : ∀ k ∈ K, k * u = u * k) {x : G} :
    x ∈ K ⊔ zpowers u ↔ ∃ k ∈ K, x = k ∨ x = k * u := by
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  let S : Subgroup G :=
    { carrier := {x | ∃ k ∈ K, x = k ∨ x = k * u}
      mul_mem' := by
        rintro x y ⟨kx, hkx, hx | hx⟩ ⟨ky, hky, hy | hy⟩
        · exact ⟨kx * ky, K.mul_mem hkx hky, Or.inl (by rw [hx, hy])⟩
        · exact ⟨kx * ky, K.mul_mem hkx hky, Or.inr (by rw [hx, hy, ← mul_assoc])⟩
        · exact ⟨kx * ky, K.mul_mem hkx hky,
            Or.inr (by rw [hx, hy, mul_assoc, ← hK ky hky, ← mul_assoc])⟩
        · exact ⟨kx * ky, K.mul_mem hkx hky, Or.inl (by
            rw [hx, hy]
            calc (kx * u) * (ky * u) = kx * ky * (u * u) :=
                  Commute.mul_mul_mul_comm (show Commute u ky from (hK ky hky).symm) kx u
              _ = kx * ky := by rw [hu, mul_one])⟩
      one_mem' := ⟨1, K.one_mem, Or.inl rfl⟩
      inv_mem' := by
        rintro x ⟨k, hk, hx | hx⟩
        · exact ⟨k⁻¹, K.inv_mem hk, Or.inl (by rw [hx])⟩
        · exact ⟨k⁻¹, K.inv_mem hk,
            Or.inr (by rw [hx, mul_inv_rev, hu_inv, hK k⁻¹ (K.inv_mem hk)])⟩ }
  constructor
  · intro hx
    have hS : K ⊔ zpowers u ≤ S :=
      sup_le (fun k hk => ⟨k, hk, Or.inl rfl⟩)
        (Subgroup.zpowers_le.mpr (show u ∈ S from ⟨1, K.one_mem, Or.inr (one_mul u).symm⟩))
    exact hS hx
  · rintro ⟨k, hk, hx | hx⟩
    · rw [hx]; exact Subgroup.mem_sup_left hk
    · rw [hx]
      exact Subgroup.mul_mem_sup hk (Subgroup.mem_zpowers u)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] {A : Subgroup G} {t : G}

end

section

open scoped commutatorElement
open scoped Pointwise
variable {G : Type} [Group G]

theorem T_eq_sup {c d : G} :
    Subgroup.closure ({c, d} : Set G) = Subgroup.zpowers c ⊔ Subgroup.zpowers d := by
  rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
    ← Subgroup.zpowers_eq_closure]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_eq_inf_of_eq_sup {D : Subgroup G} {a b : G}
    (hD : D = Subgroup.zpowers a ⊔ Subgroup.zpowers b) :
    Subgroup.centralizer (D : Set G) =
      Subgroup.centralizer ({a} : Set G) ⊓ Subgroup.centralizer ({b} : Set G) := by
  rw [hD, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
    Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_union,
    Set.mem_singleton_iff, or_imp, forall_and, forall_eq]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G] {A : Subgroup G} {t : G}

theorem mem_sup_zpowers_iff_of (htt : t * t = 1) (htA : t ∈ normalizer (A : Set G)) {x : G} :
    x ∈ A ⊔ zpowers t ↔ x ∈ A ∨ ∃ a ∈ A, x = a * t := by
  constructor
  · intro hx
    rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left A (zpowers t) ((zpowers_le).2 htA),
      Set.mem_mul] at hx
    obtain ⟨a, ha, τ, hτ, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hτ
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [show m + m = 2 * m by ring, zpow_mul, zpow_two, htt, one_zpow, mul_one]
      exact ha
    · right
      refine ⟨a, ha, ?_⟩
      rw [zpow_add_one, zpow_mul, zpow_two, htt, one_zpow, one_mul]
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact mem_sup_left hx
    · exact mul_mem (mem_sup_left ha) (mem_sup_right (mem_zpowers t))

end

section

variable {G : Type*} [Group G] {a : G} {b : G}

theorem mem_sup_zpowers_iff_exists_zpow {a b z : G} (hc : Commute a b) :
    z ∈ Subgroup.zpowers a ⊔ Subgroup.zpowers b ↔ ∃ i j : ℤ, z = a ^ i * b ^ j := by
  rw [Subgroup.zpowers_eq_closure a, Subgroup.zpowers_eq_closure b, ← Subgroup.closure_union]
  have hpair : ({a} ∪ {b} : Set G) = {a, b} := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  rw [hpair]
  constructor
  · intro hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨i, j, rfl⟩ := ihx
      obtain ⟨i', j', rfl⟩ := ihy
      refine ⟨i + i', j + j', ?_⟩
      have hcomm : b ^ j * a ^ i' = a ^ i' * b ^ j := (hc.zpow_zpow i' j).eq.symm
      calc a ^ i * b ^ j * (a ^ i' * b ^ j')
          = a ^ i * (b ^ j * a ^ i') * b ^ j' := by group
        _ = a ^ i * (a ^ i' * b ^ j) * b ^ j' := by rw [hcomm]
        _ = a ^ (i + i') * b ^ (j + j') := by
          rw [zpow_add, zpow_add]
          group
    | inv x _ ihx =>
      obtain ⟨i, j, rfl⟩ := ihx
      refine ⟨-i, -j, ?_⟩
      rw [mul_inv_rev, zpow_neg, zpow_neg, ← zpow_neg, ← zpow_neg]
      exact (hc.zpow_zpow (-i) (-j)).eq.symm
  · rintro ⟨i, j, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem (Subgroup.closure {a, b})
        (Subgroup.subset_closure (by simp)) i)
      (Subgroup.zpow_mem (Subgroup.closure {a, b})
        (Subgroup.subset_closure (by simp)) j)

end

section

variable {G : Type} [Group G]

theorem exists_zpow_mul_of_mem_sup_zpowers {H : Subgroup G} {c : G}
    (hcH : ∀ h ∈ H, h * c = c * h) {y : G} (hy : y ∈ Subgroup.zpowers c ⊔ H) :
    ∃ k : ℤ, ∃ z ∈ H, y = c ^ k * z := by
  have hN : Subgroup.zpowers c ≤ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr hcH)
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN] at hy
  obtain ⟨w, hw, z, hz, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  exact ⟨k, z, hz, rfl⟩

theorem ggQ2cn_exists_mul_zpow {X : Subgroup G} {u : G}
    (huX : X ≤ Subgroup.centralizer ({u} : Set G)) {g : G}
    (hg : g ∈ X ⊔ Subgroup.zpowers u) : ∃ c ∈ X, ∃ n : ℤ, g = c * u ^ n := by
  have hcomm : ∀ c ∈ X, ∀ n : ℤ, u ^ n * c = c * u ^ n := fun c hc n =>
    ((Commute.zpow_right (Subgroup.mem_centralizer_singleton_iff.mp (huX hc)) n).eq).symm
  let H : Subgroup G :=
    { carrier := {g | ∃ c ∈ X, ∃ n : ℤ, g = c * u ^ n}
      mul_mem' := by
        rintro _ _ ⟨c₁, hc₁, n₁, rfl⟩ ⟨c₂, hc₂, n₂, rfl⟩
        refine ⟨c₁ * c₂, X.mul_mem hc₁ hc₂, n₁ + n₂, ?_⟩
        rw [zpow_add, show c₁ * u ^ n₁ * (c₂ * u ^ n₂) = c₁ * (u ^ n₁ * c₂) * u ^ n₂ by
          simp only [mul_assoc], hcomm c₂ hc₂ n₁]
        simp only [mul_assoc]
      one_mem' := ⟨1, X.one_mem, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨c, hc, n, rfl⟩
        refine ⟨c⁻¹, X.inv_mem hc, -n, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, hcomm c⁻¹ (X.inv_mem hc) (-n)] }
  have hXH : X ≤ H := fun c hc => ⟨c, hc, 0, by simp⟩
  have huH : u ∈ H := ⟨1, X.one_mem, 1, by simp⟩
  exact (sup_le hXH (Subgroup.zpowers_le.mpr huH)) hg

end

section

variable {GroupType : Type groupUniverse} [Group GroupType]

theorem abelian_inf_le_centralizer_sup
    (first second : Subgroup GroupType)
    (first_abelian : IsMulCommutative first) (second_abelian : IsMulCommutative second) :
    first ⊓ second ≤ Subgroup.centralizer ((first ⊔ second : Subgroup GroupType) : Set GroupType) := by
  let := first_abelian
  let := second_abelian
  apply Subgroup.le_centralizer_iff.mpr
  apply sup_le
  · exact (Subgroup.le_centralizer first).trans (Subgroup.centralizer_le inf_le_left)
  · exact (Subgroup.le_centralizer second).trans (Subgroup.centralizer_le inf_le_right)

end

end

end CFSG
