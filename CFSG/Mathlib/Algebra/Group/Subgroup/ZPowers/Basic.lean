module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Computability.Reduce
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Defs.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.ZPowers.Basic`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.ZPowers.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped commutatorElement in
open Subgroup in
theorem cl_zpowers_le {W : Type} [Group W] {S : Set W} {x : W} (hx : x ∈ S) :
    zpowers x ≤ closure S :=
  Subgroup.zpowers_le.mpr (Subgroup.subset_closure hx)

theorem closure_le_normalizer_zpowers {G : Type*} [Group G] (S : Set G) (z : G)
    (h : ∀ s ∈ S, s * z = z * s) :
    Subgroup.closure S ≤ Subgroup.normalizer (Subgroup.zpowers z : Set G) := by
  refine (Subgroup.closure_le _).2 fun s hs => ?_
  have hc : Commute s z := h s hs
  have hs' : s ∈ Subgroup.centralizer (Subgroup.zpowers z : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    exact ((hc.symm).zpow_left n).eq
  exact Subgroup.centralizer_le_normalizer _ hs'

theorem conj_mem_zpowers {G : Type*} [Group G] {b w : G} (h : b⁻¹ * w * b ∈ Subgroup.zpowers w) :
    ∀ g ∈ Subgroup.zpowers w, b⁻¹ * g * b ∈ Subgroup.zpowers w := by
  rintro _ ⟨k, rfl⟩
  have e : b⁻¹ * w ^ k * b = (b⁻¹ * w * b) ^ k := by
    have := conj_zpow (a := b⁻¹) (b := w) (i := k)
    rw [inv_inv] at this
    exact this.symm
  simp only
  rw [e]
  exact zpow_mem h k

theorem eq_one_of_mem_zpowers_coprime {G : Type*} [Group G] {b a : G} {r c : ℕ} (hbr : b ^ r = 1)
    (hcop : Nat.Coprime c r) (ha : a ∈ Subgroup.zpowers b) (hac : a ^ c = 1) : a = 1 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have har : (b ^ m) ^ r = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hbr, _root_.one_zpow]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hac)
    (orderOf_dvd_of_pow_eq_one har))

open Subgroup in
theorem eq_one_or_eq_of_mem_zpowers_of_sq_eq_one {X : Type*} [Group X] {w : X} (hw : w ^ 2 = 1)
    {x : X} (hx : x ∈ zpowers w) : x = 1 ∨ x = w := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  have h2 : w ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hw]
  rw [zpow_eq_zpow_emod k h2]
  have h0 := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h]
  · exact Or.inl (zpow_zero w)
  · exact Or.inr (zpow_one w)

theorem eq_one_or_eq_of_mem_zpowers_sq {X : Type*} [Group X] {u v : X} (hv : v * v = 1)
    (h : u ∈ Subgroup.zpowers v) : u = 1 ∨ u = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, hv, one_zpow]
  · right
    rw [zpow_add_one, zpow_mul, zpow_two, hv, one_zpow, one_mul]

theorem eq_one_or_eq_or_eq_inv_of_mem_zpowers {G : Type*} [Group G] {w u : G} (hw : w ^ 3 = 1)
    (hu : u ∈ Subgroup.zpowers w) : u = 1 ∨ u = w ∨ u = w⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  have hw' : w ^ (3 : ℤ) = 1 := by rw [zpow_ofNat]; exact hw
  have hk : w ^ k = w ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3, zpow_add, zpow_mul, hw', one_zpow, mul_one]
  rw [hk]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
  · exact Or.inl (zpow_zero w)
  · exact Or.inr (Or.inl (zpow_one w))
  · refine Or.inr (Or.inr (eq_inv_of_mul_eq_one_left ?_))
    rw [← zpow_add_one]
    exact hw'

theorem eq_one_or_self_or_inv {Q : Type} [Group Q] {e x : Q} (he3 : e ^ 3 = 1)
    (hx : x ∈ Subgroup.zpowers e) : x = 1 ∨ x = e ∨ x = e⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h3 : e ^ (3 : ℤ) = 1 := by simpa using he3
  have hk : e ^ k = e ^ (k % 3) := by
    have hk3 : k = k % 3 + 3 * (k / 3) := by omega
    conv_lhs => rw [hk3]
    rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [hk]
  rcases hr with h | h | h
  · left
    rw [h]
    simp
  · right
    left
    rw [h]
    simp
  · right
    right
    rw [h]
    have h21 : e ^ (2 : ℤ) * e = 1 := by
      rw [← zpow_add_one, show (2 : ℤ) + 1 = 3 by norm_num, h3]
    exact eq_inv_of_mul_eq_one_left h21

theorem eq_or_eq_inv_of_mem_zpowers {G : Type*} [Group G] {c f : G} (hc3 : c ^ 3 = 1)
    (hc1 : c ≠ 1) (hf : f ∈ Subgroup.zpowers c) (hf1 : f ≠ 1) : f = c ∨ f = c⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
  have ho : orderOf c = 3 := orderOf_eq_prime hc3 hc1
  have hk : c ^ k = c ^ (k % 3) := by
    have := zpow_mod_orderOf c k
    rw [ho] at this
    exact this.symm
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h
  · exact absurd (by rw [hk, h, zpow_zero]) hf1
  · left
    rw [hk, h, zpow_one]
  · right
    have h2 : c ^ (2 : ℤ) = c ^ 2 := by norm_cast
    rw [hk, h, h2]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hc3)

theorem exists_eq_zpowers {X : Type*} [Group X] (H : Subgroup X) [IsCyclic H] :
    ∃ g : X, H = Subgroup.zpowers g := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  · rintro ⟨k, rfl⟩
    exact H.zpow_mem g.2 k

theorem exists_eq_zpowers_of_isCyclic {G : Type*} [Group G] {X : Subgroup G} (hX : IsCyclic X) :
    ∃ x ∈ X, X = Subgroup.zpowers x := by
  obtain ⟨⟨x, hxX⟩, hgen⟩ := IsCyclic.exists_generator (α := X)
  refine ⟨x, hxX, le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.2 hxX)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨y, hy⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩

open Subgroup in
theorem exists_gen_of_cyclic {Q : Type} [Group Q] {T : Subgroup Q} (hT : IsCyclic ↥T) :
    ∃ g ∈ T, ∀ t ∈ T, t ∈ zpowers g := by
  obtain ⟨g, hg⟩ := hT.exists_generator
  refine ⟨g, g.2, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hg ⟨t, ht⟩)
  exact mem_zpowers_iff.mpr ⟨n, by simpa using congrArg Subtype.val hn⟩

theorem exists_pow_lt_three_of_mem_zpowers {H : Type*} [Group H] {d x : H} (hd3 : d ^ 3 = 1)
    (hx : x ∈ Subgroup.zpowers d) : ∃ p : ℕ, p < 3 ∧ x = d ^ p := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hd3' : d ^ (3 : ℤ) = 1 := by
    rw [zpow_ofNat]
    exact hd3
  have hmod : d ^ k = d ^ (k % 3) := by
    have hk : k = k % 3 + 3 * (k / 3) := by omega
    conv_lhs => rw [hk]
    rw [zpow_add, zpow_mul, hd3', one_zpow, mul_one]
  have hnn : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  refine ⟨(k % 3).toNat, by omega, ?_⟩
  rw [hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]

theorem exists_pow_of_mem_zpowers {H : Type} [Group H] {z y : H} (hz : z ^ 3 = 1)
    (hy : y ∈ Subgroup.zpowers z) : ∃ n : ℕ, y = z ^ n := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  refine ⟨(i % 3).toNat, ?_⟩
  have h3 : z ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact hz
  rw [zpow_eq_zpow_emod i h3, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]

theorem keyRR_mem_normalizer_zpowers {G : Type} [Group G] {g x : G}
    (h : Commute g x) : g ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  have hx : (MulAut.conj g) x = x := by
    change g * x * g⁻¹ = x
    rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]
  change Subgroup.zpowers ((MulAut.conj g) x) = Subgroup.zpowers x
  rw [hx]

open Subgroup in
theorem map_mem_zpowers {E F : Type*} [Group E] [Group F] (f : E →* F) {a x : E}
    (hx : x ∈ zpowers a) : f x ∈ zpowers (f a) := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  exact ⟨k, (map_zpow f a k).symm⟩

theorem map_zpowers_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    (Subgroup.zpowers g).map e.toMonoidHom = Subgroup.zpowers (e g) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
    exact Subgroup.mem_zpowers (e g)
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers g)

theorem mem_normalizer_zpowers_of_conj614 {G : Type*} [Group G] {r y : G}
    (h1 : r * y * r⁻¹ ∈ Subgroup.zpowers y) (h2 : r⁻¹ * y * r ∈ Subgroup.zpowers y) :
    r ∈ Subgroup.normalizer (Subgroup.zpowers y : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    rw [← conj_zpow]
    exact Subgroup.zpow_mem _ h1 k
  · intro hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    have e : h = (r⁻¹ * y * r⁻¹⁻¹) ^ k := by
      rw [conj_zpow, hk]
      group
    rw [e]
    exact Subgroup.zpow_mem _ (by simpa using h2) k

open Subgroup in
theorem mem_normalizer_zpowers_of_conj_inv {X : Type*} [Group X] {a b : X}
    (h : b * a * b⁻¹ = a⁻¹) : b ∈ normalizer ((zpowers a : Subgroup X) : Set X) := by
  have h' : b⁻¹ * a * b = a⁻¹ := by
    have e : a = b⁻¹ * (b * a * b⁻¹) * b := by group
    rw [h] at e
    calc b⁻¹ * a * b = (b⁻¹ * a⁻¹ * b)⁻¹ := by group
      _ = a⁻¹ := by rw [← e]
  have hc : ∀ c : X, c * a * c⁻¹ = a⁻¹ → ∀ k : ℤ, c * a ^ k * c⁻¹ = a ^ (-k) := by
    intro c hc k
    have e : c * a ^ k * c⁻¹ = (c * a * c⁻¹) ^ k := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
    rw [e, hc, zpow_neg, inv_zpow]
  rw [mem_normalizer_iff]
  intro g
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact Subgroup.mem_zpowers_iff.2 ⟨-k, (hc b h k).symm⟩
  · intro hg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hg
    have hg' : g = b⁻¹ * a ^ k * b⁻¹⁻¹ := by
      rw [hk]; group
    rw [hg', hc b⁻¹ (by rw [inv_inv]; exact h') k]
    exact Subgroup.zpow_mem _ (mem_zpowers a) _

theorem mem_zpowers_cases {G : Type*} [Group G] {a x : G} (ha : a ^ 3 = 1)
    (hx : x ∈ Subgroup.zpowers a) : x = 1 ∨ x = a ∨ x = a * a := by
  have hfin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, ha⟩
  obtain ⟨n, rfl⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hx
  show a ^ n = 1 ∨ a ^ n = a ∨ a ^ n = a * a
  rw [pow_eq_pow_mod n ha]
  have h3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 3)
  · left; simp
  · right; left; simp
  · right; right; rw [pow_two]

open scoped Pointwise in
open Subgroup in
theorem mem_zpowers_comm {G : Type} [Group G] {x y t : G} (hy : y ∈ zpowers x)
    (hc : x * t = t * x) : y * t = t * y := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
  exact Commute.zpow_left (show Commute x t from hc) k

theorem mem_zpowers_conj_iff {G : Type*} [Group G] (g s x : G) :
    x ∈ Subgroup.zpowers (g * s * g⁻¹) ↔ g⁻¹ * x * g ∈ Subgroup.zpowers s := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [conj_zpow]; group⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [conj_zpow, hk]; group⟩

theorem mem_zpowers_iff_of_mul_self {K : Type*} [Group K] {u z : K} (hu : u * u = 1) :
    z ∈ Subgroup.zpowers u ↔ z = 1 ∨ z = u := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl (by rw [zpow_mul, zpow_two, hu, one_zpow])
    · exact Or.inr (by rw [zpow_add_one, zpow_mul, zpow_two, hu, one_zpow, one_mul])
  · rintro (rfl | rfl)
    exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]

theorem mem_zpowers_iff_of_sq {G : Type} [Group G] {w : G} (hw : w * w = 1) {x : G} :
    x ∈ Subgroup.zpowers w ↔ x = 1 ∨ x = w := by
  constructor
  · rintro ⟨k, rfl⟩
    have hw2 : w ^ (2 : ℤ) = 1 := by rw [zpow_two, hw]
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
    · left
      show w ^ k = 1
      rw [hm, zpow_mul, hw2, one_zpow]
    · right
      show w ^ k = w
      rw [hm, zpow_add, zpow_mul, hw2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

theorem mem_zpowers_iff_pow {M : Type*} [Group M] {α β : M} (h3 : α ^ 3 = 1)
    (h : β ∈ Subgroup.zpowers α) : ∃ i : ℕ, β = α ^ i := by
  have hfin : IsOfFinOrder α := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, h3⟩
  rw [← hfin.mem_powers_iff_mem_zpowers] at h
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp h
  exact ⟨i, hi.symm⟩

theorem mem_zpowers_map_iff {M N : Type*} [Group M] [Group N] (f : M →* N)
    (hf : Function.Injective f) (a b : M) :
    f a ∈ Subgroup.zpowers (f b) ↔ a ∈ Subgroup.zpowers b := by
  rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hf (by rw [map_zpow, hk])⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_zpow, hk]⟩

theorem mem_zpowers_of_mem_zpowers_of_ne_one {X : Type*} [Group X] {x z : X} (hx3 : x ^ 3 = 1)
    (hz : z ∈ Subgroup.zpowers x) (hz1 : z ≠ 1) : x ∈ Subgroup.zpowers z := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have h3 : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx3
  have hk : x ^ k = x ^ (k % 3) := by
    have hx3o : orderOf x = 3 := orderOf_eq_prime hx3 (by rintro rfl; exact hz1 (by simp))
    rw [← zpow_mod_orderOf, hx3o]
    rfl
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · exact absurd (by rw [hk, hr, zpow_zero]) hz1
  · rw [hk, hr, zpow_one]
    exact Subgroup.mem_zpowers x
  · refine Subgroup.mem_zpowers_iff.mpr ⟨2, ?_⟩
    rw [hk, hr, ← zpow_mul]
    have : x ^ ((2 : ℤ) * 2) = x ^ (3 : ℤ) * x := by
      rw [← zpow_add_one]
      norm_num
    rw [this, h3, one_mul]

open scoped Pointwise in
open Subgroup in
theorem mem_zpowers_of_sq_one {H : Type} [Group H] {c e : H} (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1)
    (he : e ∈ zpowers c) : e = 1 ∨ e = c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hoc : orderOf c = 2 := orderOf_eq_prime hc2 hc1
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
  have hmod : c ^ k = c ^ (k % (orderOf c : ℤ)) := (zpow_mod_orderOf c k).symm
  rw [hoc] at hmod
  have hk : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by
    push_cast
    exact Int.emod_two_eq_zero_or_one k
  rw [hmod]
  rcases hk with h | h
  · left
    rw [h, zpow_zero]
  · right
    rw [h, zpow_one]

theorem mem_zpowers_pow {M : Type*} [Group M] {w : M} (hw3 : w ^ 3 = 1) {r : ℕ}
    (hr : ¬ 3 ∣ r) : w ∈ Subgroup.zpowers (w ^ r) := by
  have hr' : r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hw : ∀ n : ℕ, w ^ n = w ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hw3, one_pow, one_mul]
  rcases hr' with h | h
  · rw [hw r, h, pow_one]
    exact Subgroup.mem_zpowers w
  · refine ⟨2, ?_⟩
    change (w ^ r) ^ (2 : ℤ) = w
    rw [zpow_ofNat, ← pow_mul, hw, show r * 2 % 3 = 1 by omega, pow_one]

theorem mem_zpowers_sub {G : Type*} [Group G] {H : Subgroup G} (c x : H) :
    x ∈ Subgroup.zpowers c ↔ (x : G) ∈ Subgroup.zpowers (c : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩

theorem mem_zpowers_three_cases {G : Type*} [Group G] {x y : G} (hx3 : x ^ 3 = 1)
    (hx1 : x ≠ 1) (hy : y ∈ Subgroup.zpowers x) : y = 1 ∨ y = x ∨ y = x ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  have h3 : ((orderOf x : ℕ) : ℤ) = 3 := by rw [hord]; norm_num
  rw [← zpow_mod_orderOf, h3] at hk
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk3 with h | h | h
  · left
    rw [← hk, h, zpow_zero]
  · right; left
    rw [← hk, h, zpow_one]
  · right; right
    simp [← hk, h]

theorem modelB_exists_pow_lt_three {G : Type*} [Group G] {x u : G}
    (hx : x ^ 3 = 1) (hu : u ∈ Subgroup.zpowers x) : ∃ i : ℕ, i < 3 ∧ x ^ i = u := by
  classical
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, hx⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hfin.mem_zpowers_iff_mem_range_orderOf.1 hu)
  exact ⟨i, lt_of_lt_of_le (Finset.mem_range.1 hi) (orderOf_le_of_pow_eq_one (by norm_num) hx),
    rfl⟩

theorem mul_comm_of_conj_mem_zpowers {H : Type*} [Group H] {x y : H} (hx : x ^ 3 = 1)
    (hy : y ^ 3 = 1) (hxy : x * y * x⁻¹ ∈ Subgroup.zpowers y) : x * y = y * x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxy
  have hy3 : y ^ (3 : ℤ) = 1 := by exact_mod_cast hy
  have hk' : y ^ (k % 3) = x * y * x⁻¹ := by
    rw [← hk]
    conv_rhs => rw [← Int.emod_add_mul_ediv k 3]
    rw [zpow_add, zpow_mul, hy3, one_zpow, mul_one]
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  have key : x * y * x⁻¹ = y ∨ y = 1 := by
    obtain hm | hm | hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    · right
      rw [hm, zpow_zero] at hk'
      calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
        _ = 1 := by rw [← hk']; group
    · left
      rw [hm, zpow_one] at hk'
      exact hk'.symm
    · right
      rw [hm] at hk'
      have e2 : x * y * x⁻¹ = y ^ 2 := by rw [← hk']; norm_cast
      have e4 : x * y ^ 2 * x⁻¹ = y := by
        rw [← conj_pow, e2, ← pow_mul, show 2 * 2 = 1 + 3 from rfl, pow_add, hy, mul_one,
          pow_one]
      have e3 : x * (x * x) * y * (x * (x * x))⁻¹ = y ^ 2 := by
        calc x * (x * x) * y * (x * (x * x))⁻¹ = x * (x * (x * y * x⁻¹) * x⁻¹) * x⁻¹ := by
              group
          _ = y ^ 2 := by rw [e2, e4, e2]
      rw [← pow_three, hx, one_mul, inv_one, mul_one, pow_two] at e3
      calc y = y⁻¹ * (y * y) := by group
        _ = y⁻¹ * y := by rw [← e3]
        _ = 1 := inv_mul_cancel y
  rcases key with h | h
  · calc x * y = x * y * x⁻¹ * x := by group
      _ = y * x := by rw [h]
  · rw [h, mul_one, one_mul]

theorem normal_zpowers_of_central {C' : Type} [Group C'] {z : C'} (hz : ∀ g : C', g * z = z * g) :
    (Subgroup.zpowers z).Normal :=
  ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := hn
    have h1 : g * z ^ k = z ^ k * g := (Commute.zpow_right (show Commute g z from hz g) k).eq
    have : g * z ^ k * g⁻¹ = z ^ k := by rw [h1]; group
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) k⟩

theorem normalizer_zpowers_of_commute {G : Type*} [Group G] {g c : G} (hc : g * c = c * g) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G) := by
  refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun h hh => ?_)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  exact (Commute.zpow_left (show Commute c g from hc.symm) k).eq

theorem not_mem_zpowers_of_pow_three {G : Type*} [Group G] {g h : G} (hg : g ^ 3 = 1)
    (h1 : h ≠ 1) (h2 : h ≠ g) (h3 : h ≠ g ^ 2) : h ∉ Subgroup.zpowers g := by
  intro hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  rw [zpow_eq_zpow_emod' k hg] at hk
  have hk3 : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨ k % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hk3 with h | h | h
  · rw [h, zpow_zero] at hk
    exact h1 hk.symm
  · rw [h, zpow_one] at hk
    exact h2 hk.symm
  · rw [h] at hk
    exact h3 (by rw [← hk]; norm_cast)

theorem pow_eq_one_of_mem_zpowers {G : Type*} [Group G] {g y : G} {n : ℕ} (hg : g ^ n = 1)
    (hy : y ∈ Subgroup.zpowers g) : y ^ n = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

theorem pow_eq_one_of_mem_zpowers' {R : Type*} [Group R] {h : R} {p : ℕ} (hh : h ^ p = 1)
    {x : R} (hx : x ∈ Subgroup.zpowers h) : x ^ p = 1 := by
  obtain ⟨k, rfl⟩ := hx
  change (h ^ k) ^ p = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hh, one_zpow]

theorem pow_five_of_mem_zpowers {G : Type*} [Group G] {a y : G} (ha : a ^ 5 = 1)
    (hy : y ∈ Subgroup.zpowers a) : y ^ 5 = 1 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ha, _root_.one_zpow]

theorem pow_three_eq_one_of_mem_zpowers {W : Type*} [Group W] {c z : W} (hc : c ^ 3 = 1)
    (hz : z ∈ Subgroup.zpowers c) : z ^ 3 = 1 := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]

theorem pow_three_of_mem_zpowers {G : Type} [Group G] {y c : G} (hy3 : y ^ 3 = 1)
    (hc : c ∈ Subgroup.zpowers y) : c ^ 3 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy3, one_zpow]

open scoped commutatorElement in
open Subgroup in
theorem smallSub_mem_zpowers_sub {G : Type} [Group G] {H : Subgroup G} (a g : H) :
    g ∈ zpowers a ↔ (g : G) ∈ zpowers (a : G) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    exact mem_zpowers_iff.mpr ⟨k, by rw [← hk]; simp⟩
  · intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    exact mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩

theorem stepA_mem_zpowers_cases {G : Type} [Group G] {s x : G} (hs2 : s * s = 1) (hs1 : s ≠ 1)
    (hx : x ∈ Subgroup.zpowers s) : x = 1 ∨ x = s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf s = 2 := orderOf_eq_prime (by rw [sq]; exact hs2) hs1
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hmod := zpow_mod_orderOf s k
  rw [hord] at hmod
  have hk : k % ((2 : ℕ) : ℤ) = 0 ∨ k % ((2 : ℕ) : ℤ) = 1 := by omega
  rcases hk with h0 | h1
  · left
    rw [← hmod, h0, zpow_zero]
  · right
    rw [← hmod, h1, zpow_one]

theorem vc_zpow_three {K : Type} [Group K] {g : K} (h : g ^ 3 = 1) {x : K}
    (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g ∨ x = g⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h3 : g ^ (3 : ℤ) = 1 := by rw [zpow_ofNat]; exact h
  have e : g ^ k = g ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · left
    rw [e, h0]
    simp
  · right
    left
    rw [e, h1]
    simp
  · right
    right
    rw [e, h2]
    have : g ^ (2 : ℤ) * g = 1 := by rw [← zpow_add_one]; exact h3
    exact eq_inv_of_mul_eq_one_left this

theorem wsup_mem_zpowers_iff {Y : Type*} [Group Y] {y : Y} (hy : y * y = 1) {g : Y} :
    g ∈ Subgroup.zpowers y ↔ g = 1 ∨ g = y := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_mul, zpow_two, hy, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, hy, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

open scoped commutatorElement Pointwise in
open Subgroup in
theorem zjr_comm_zpowers {B : Type*} [Group B] (x : B) :
    ∀ a ∈ zpowers x, ∀ b ∈ zpowers x, a * b = b * a := by
  intro a ha b hb
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 ha
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hb
  exact (Commute.zpow_zpow_self x m n).eq

theorem zpowers_commute {Γ : Type} [Group Γ] {x y : Γ} (h : x * y = y * x) :
    ∀ a ∈ Subgroup.zpowers x, ∀ b ∈ Subgroup.zpowers y, a * b = b * a := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact (Commute.zpow_zpow (show Commute x y from h) i j).eq

theorem zpowers_conj {G : Type} [Group G] {b x : G}
    (h : Subgroup.zpowers b = Subgroup.zpowers x) (t : G) :
    Subgroup.zpowers (t * b * t⁻¹) = Subgroup.zpowers (t * x * t⁻¹) := by
  have := congrArg (Subgroup.map (MulAut.conj t).toMonoidHom) h
  simpa [MonoidHom.map_zpowers, MulAut.conj_apply] using this

open scoped Pointwise in
open Subgroup in
theorem zpowers_cross_comm {A : Type*} [Group A] {y₀ y₂ : A} (h : y₀ * y₂ = y₂ * y₀) :
    ∀ a ∈ zpowers y₀, ∀ b ∈ zpowers y₂, a * b = b * a := by
  intro a ha b hb
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
  exact (Commute.zpow_zpow (show Commute y₀ y₂ from h) i j).eq

theorem zpowers_cube {G : Type} [Group G] {x : G} (hx : x ^ 3 = 1) {c : G}
    (hc : c ∈ Subgroup.zpowers x) : c ^ 3 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

theorem zpowers_cube_of {G : Type} [Group G] {c : G} (hc : c ^ 3 = 1) :
    ∀ a ∈ Subgroup.zpowers c, a ^ 3 = 1 := by
  intro a ha
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]

theorem zpowers_eq_of_mem_zpowers_of_cube_eq_one {G : Type*} [Group G] {x y : G}
    (hx : x ^ 3 = 1) (hx1 : x ≠ 1) (hy : y ^ 3 = 1) (hy1 : y ≠ 1)
    (hyx : y ∈ Subgroup.zpowers x) : Subgroup.zpowers y = Subgroup.zpowers x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx3 : orderOf x = 3 := orderOf_eq_prime (p := 3) hx hx1
  have hy3 : orderOf y = 3 := orderOf_eq_prime (p := 3) hy hy1
  have : Finite ↥(Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hx3]; norm_num)
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyx) ?_
  simp [Nat.card_zpowers, hx3, hy3]

theorem zpowers_involution {X : Type*} [Group X] {x : X} (hx2 : x * x = 1) :
    ∀ y ∈ Subgroup.zpowers x, y = 1 ∨ y = x := by
  intro y hy
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hx2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m = 2 * k ∨ m = 2 * k + 1 := by
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
  rcases hk with hk | hk
  · left
    rw [hk, zpow_mul, h2, one_zpow]
  · right
    rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem zpowers_le_normalizer_of_commute {Y : Type*} [Group Y] {a b : Y} (hab : a * b = b * a) :
    Subgroup.zpowers a ≤ Subgroup.normalizer (Subgroup.zpowers b : Set Y) := by
  have hc : Commute a b := hab
  rw [Subgroup.zpowers_le]
  refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun h hh => ?_)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  exact (hc.zpow_right k).eq.symm

theorem zpowers_ne_bot_of_ne_one {Γ : Type*} [Group Γ] {u : Γ} (hu : u ≠ 1) :
    Subgroup.zpowers u ≠ ⊥ := fun h =>
  hu (Subgroup.zpowers_eq_bot.mp h)

theorem zpowers_pow_eq_one {K : Type} [Group K] {ψ : K} {m : ℕ} (h : ψ ^ m = 1) {σ : K}
    (hσ : σ ∈ Subgroup.zpowers ψ) : σ ^ m = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  rw [← zpow_natCast, ← zpow_mul, mul_comm k (m : ℤ), zpow_mul, zpow_natCast, h, one_zpow]

open Subgroup in
theorem zpowers_sq_cases {G : Type*} [Group G] (z : G) (hz : z * z = 1) (y : G)
    (hy : y ∈ zpowers z) : y = 1 ∨ y = z := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hy
  have h2 : z ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hz
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [zpow_mul, h2, one_zpow]
  · right
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem zpowers_sq_eq {G : Type*} [Group G] {x : G} (hx : x ^ 3 = 1) :
    Subgroup.zpowers (x ^ 2) = Subgroup.zpowers x := by
  have hx2 : x ^ 2 = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hx
  rw [hx2, Subgroup.zpowers_inv]

open Subgroup in
theorem zpowers_subgroupOf_eq {G : Type*} [Group G] {M : Subgroup G} {x : G} (hx : x ∈ M) :
    (zpowers x).subgroupOf M = zpowers (⟨x, hx⟩ : M) := by
  apply map_injective M.subtype_injective
  rw [map_subgroupOf_eq_of_le (zpowers_le.mpr hx), MonoidHom.map_zpowers]
  rfl

section

open Subgroup
variable {C' : Type} [Group C']

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem conj_mem_zpowers_of_mem_normalizer {a g : G} (hg : g ∈ normalizer (zpowers a : Set G)) :
    g * a * g⁻¹ ∈ zpowers a :=
  (mem_normalizer_iff.1 hg a).1 (mem_zpowers a)

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G}

theorem zpowers_mk_eq {t : G} (ht : t ∈ H) :
    zpowers (⟨t, ht⟩ : H) = (zpowers t).subgroupOf H := by
  ext x
  rw [mem_subgroupOf, mem_zpowers_iff, mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

end

section

open Subgroup
variable {G : Type*} [Group G] {d : G}

theorem comm_of_mem_zpowers' {g x : G} (hg : g * d = d * g) (hx : x ∈ zpowers d) :
    g * x = x * g := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  exact (Commute.zpow_right (show Commute g d from hg) k).eq

theorem comm_of_zpowers {x y : G} (hx : x ∈ zpowers (d : G)) (hy : y ∈ zpowers d) :
    x * y = y * x := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  obtain ⟨l, rfl⟩ := mem_zpowers_iff.mp hy
  exact (Commute.zpow_zpow_self d k l).eq

end

section

open Subgroup
variable {G : Type} [Group G]

theorem conj_inv_of_mem_zpowers {s u x : G} (hu : u * s * u⁻¹ = s⁻¹) (hx : x ∈ zpowers s) :
    u * x * u⁻¹ = x⁻¹ := by
  obtain ⟨k, rfl⟩ := hx
  beta_reduce
  rw [← conj_zpow, hu, inv_zpow]

end

section

open Subgroup
variable {G : Type} [Group G] (Y : Subgroup G)

theorem map_subtype_zpowers (y : ↥Y) : (zpowers y).map Y.subtype = zpowers (y : G) :=
  MonoidHom.map_zpowers Y.subtype y

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_or_eq_of_mem_zpowers_of_sq {g x : G} (hg : g ^ 2 = 1) (hx : x ∈ zpowers g) :
    x = 1 ∨ x = g := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left; rw [zpow_mul, zpow_two, ← pow_two, hg, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, ← pow_two, hg, one_zpow, one_mul, zpow_one]

omit [Finite G] in
theorem le_normalizer_zpowers_of_central {S : Subgroup G} {z : G} (hz : ∀ s ∈ S, s * z = z * s) :
    S ≤ normalizer ((zpowers z : Subgroup G) : Set G) := by
  intro s hs
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hc : Commute s z := hz s hs
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have := (Commute.zpow_right hc n).eq
    show z ^ n = s * z ^ n * s⁻¹
    rw [this]; group
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : z ^ n = s * y * s⁻¹ := hn
    show z ^ n = y
    calc z ^ n = s⁻¹ * z ^ n * s := by
          have := (Commute.zpow_right hc.inv_left n).eq
          rw [this]; group
      _ = s⁻¹ * (s * y * s⁻¹) * s := by rw [hn']
      _ = y := by group

omit [Finite G] in
theorem mem_normalizer_zpowers_of {a y : G} (h1 : a * y * a⁻¹ ∈ zpowers y)
    (h2 : a⁻¹ * y * a ∈ zpowers y) : a ∈ normalizer (zpowers y : Set G) := by
  rw [mem_normalizer_iff]
  intro w
  constructor
  · intro hw
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hw
    rw [← conj_zpow]
    exact zpow_mem h1 i
  · intro hw
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hw
    have hw' : w = a⁻¹ * (a * w * a⁻¹) * a := by group
    rw [hw', ← hi]
    have h2' : a⁻¹ * y * a⁻¹⁻¹ ∈ zpowers y := by rwa [inv_inv]
    have := conj_zpow (a := a⁻¹) (b := y) (i := i)
    rw [inv_inv] at this
    rw [← this]
    exact zpow_mem (by rwa [inv_inv] at h2') i

end

section

open Subgroup
variable {G : Type} [Group G] {t : G}

theorem zpowers_comm_t {z : G} (hz : z ∈ zpowers t) : z * t = t * z := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hz
  exact (Commute.zpow_left (Commute.refl t) k).eq

end

section

open Subgroup
variable {H : Type} [Group H]

end

section

open Subgroup
variable {M : Type*} [Group M]

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem zpowers_sq_eq_one {x : X} (hxx : x * x = 1) : ∀ y ∈ zpowers x, y * y = 1 := by
  intro y hy
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
  rw [← zpow_add, ← two_mul, zpow_mul, zpow_two, hxx, one_zpow]

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X] {i : ℕ}

omit [Finite X] in
theorem mem_zpowers_conj {a w : X} (g : X) (hw : w ∈ zpowers a) :
    g⁻¹ * w * g ∈ zpowers (g⁻¹ * a * g) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  have := conj_zpow (a := g⁻¹) (b := a) (i := k)
  rw [inv_inv] at this
  exact this

end

section

open commutatorElement Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_or_eq_of_mem_zpowers_of_mul_self {z c : G} (hz : z * z = 1) (hc : c ∈ Subgroup.zpowers z) :
    c = 1 ∨ c = z := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  rw [zpow_eq_zpow_emod' k (n := 2) (by rw [pow_two]; exact hz)]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h]

end

section

open scoped BigOperators Classical
variable {E : Type*} [Group E]

theorem mem_normalizer_zpowers_of_inv_conj {a w : E} (ha : a⁻¹ * w * a = w⁻¹) :
    a ∈ Subgroup.normalizer (Subgroup.zpowers w : Set E) := by
  have hw : w = a * w⁻¹ * a⁻¹ := by
    rw [← ha]
    group
  have ha' : a * w * a⁻¹ = w⁻¹ := by
    calc a * w * a⁻¹ = (a * w⁻¹ * a⁻¹)⁻¹ := by group
      _ = w⁻¹ := by rw [← hw]
  rw [Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · intro hn
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [← conj_zpow, ha']
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers w)) k
  · intro hn
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hn' : n = (a⁻¹ * w * a⁻¹⁻¹) ^ k := by
      rw [conj_zpow, hk]
      group
    rw [hn', inv_inv, ha]
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers w)) k

end

section

open scoped Classical Pointwise
variable {G : Type} [Group G]

theorem normalizer_zpowers_le_pow (u : G) (k : ℕ) :
    Subgroup.normalizer (Subgroup.zpowers u : Set G) ≤
      Subgroup.normalizer (Subgroup.zpowers (u ^ k) : Set G) := by
  have hsub : ∀ g ∈ Subgroup.normalizer (Subgroup.zpowers u : Set G),
      ∀ h ∈ Subgroup.zpowers (u ^ k), g * h * g⁻¹ ∈ Subgroup.zpowers (u ^ k) := by
    intro g hg h hh
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hg u).mp (Subgroup.mem_zpowers u))
    have : g * (u ^ k) ^ j * g⁻¹ = ((u ^ k) ^ j) ^ i := by
      rw [← MulAut.conj_apply, map_zpow, map_pow, MulAut.conj_apply, ← hi, ← zpow_natCast,
        ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      ring_nf
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.zpow_mem_zpowers _ _) _
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨hsub g hg h, fun hgh => ?_⟩
  have := hsub g⁻¹ (Subgroup.inv_mem _ hg) _ hgh
  simpa [mul_assoc] using this

end

section

open scoped Classical commutatorElement Pointwise symmDiff
variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
theorem conj_of_mem_zpowers {g c : G} (hgz : g * z = z * g) (hc : c ∈ Subgroup.zpowers z) :
    g * c * g⁻¹ = c := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  have : g * z * g⁻¹ = z := mul_inv_eq_iff_eq_mul.mpr hgz
  rw [← conj_zpow, this]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem zpowers_le_normalizer_of_inv {a c : G} (ha : a * a = 1) (hac : a * c * a⁻¹ = c⁻¹) :
    zpowers a ≤ normalizer ((zpowers c : Subgroup G) : Set G) := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have key : ∀ k : ℤ, a * c ^ k * a⁻¹ = c ^ (-k) := fun k => by
    rw [← conj_zpow, hac, inv_zpow']
  rw [zpowers_le, mem_normalizer_iff]
  intro z
  rw [mem_zpowers_iff, mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨-k, (key k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h1 : z = a⁻¹ * c ^ k * a := by rw [hk]; group
    rw [h1, show a⁻¹ * c ^ k * a = a * c ^ k * a⁻¹ by rw [hai], key]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem commute_zpowers_right {x y : G} (h : x * y = y * x) :
    ∀ w ∈ zpowers y, x * w = w * x := by
  intro w hw
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hw
  exact (Commute.zpow_right (show Commute x y from h) k).eq

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eq_one_of_sq_of_mem_zpowers {e u : G} (he : e ^ 3 = 1) (hu : u ∈ zpowers e)
    (h : u * u = 1) : u = 1 := by
  have hu3 : u ^ 3 = 1 := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
  calc u = u ^ 3 * (u * u)⁻¹ := by
        rw [show u ^ 3 = u * u * u by rw [pow_succ, pow_succ, pow_one]]
        group
    _ = 1 := by rw [hu3, h]; simp

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem mem_normalizer_zpowers_of_inv {t y : G} (h : t * y * t⁻¹ = y⁻¹) :
    t ∈ Subgroup.normalizer (Subgroup.zpowers y : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers (t * y * t⁻¹) = _
  rw [h, Subgroup.zpowers_inv]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
theorem conj_of_commute_zpowers {m : G} (hmz : m * z = z * m) {g : G} (hg : g ∈ Subgroup.zpowers z) :
    m * g * m⁻¹ = g := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have : m * z * m⁻¹ = z := by rw [hmz]; group
  rw [← conj_zpow, this]

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem fixRR_commute_of_zpowers {a y w : K} (ha : Commute a y) (hw : w ∈ zpowers a) :
    Commute w y := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  exact ha.zpow_left k

omit [Finite K] in
theorem threeComm_cent {t r g : K} (hr : r * t = t * r) (hg : g ∈ zpowers t) : r * g = g * r := by
  obtain ⟨n, rfl⟩ := hg
  exact ((show Commute r t from hr).zpow_right n).eq

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K] {t : K}

omit [Finite K] in
theorem conclC_sq_one {t σ : K} (ht2 : t ^ 2 = 1) (hσ : σ ∈ zpowers t) : σ ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht2, one_zpow]

end

section

open scoped commutatorElement
open Subgroup
variable {Γ : Type} [Group Γ]

lemma zpowers_eq_one_or_self {z x : Γ} (h1 : z ≠ 1) (h2 : z * z = 1)
    (hx : x ∈ Subgroup.zpowers z) : x = 1 ∨ x = z := by
  have hz2 : z ^ 2 = 1 := by rw [pow_two]; exact h2
  have horder : orderOf z = 2 := orderOf_eq_prime hz2 h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk' : z ^ (k % 2 : ℤ) = x := by
    rw [← hk, ← zpow_mod_orderOf z k, horder]
    congr 1
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1'
  · left; rw [← hk', h0, zpow_zero]
  · right; rw [← hk', h1', zpow_one]

end

section

open scoped commutatorElement
variable {A : Type*} [Group A]

theorem mem_zpowers_of_sq {b x : A} (hb : b ^ 2 = 1) (hx : x ∈ Subgroup.zpowers b) :
    x = 1 ∨ x = b := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_ofNat, hb, one_zpow]
  · right
    rw [zpow_add, zpow_mul, zpow_ofNat, hb, one_zpow, one_mul, zpow_one]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem zpow_conj_of_conj_inv {M σ : G} (hσ : σ * M * σ⁻¹ = M⁻¹) {x : G}
    (hx : x ∈ Subgroup.zpowers M) : σ * x * σ⁻¹ = x⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← conj_zpow, hσ, _root_.inv_zpow]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem zpowers_order3_eq {g x : G} (hg : g ^ 3 = 1) (hx : x ∈ Subgroup.zpowers g) (h1 : x ≠ 1)
    (h2 : x ≠ g) : x = g⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact h1 (by simp)
  have hord : orderOf g = 3 := orderOf_eq_prime hg hg1
  rw [← zpow_mod_orderOf, hord] at h1 h2 ⊢
  have hk : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have hk3 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  interval_cases hm : k % 3
  · exact absurd (by simp) h1
  · exact absurd (by simp) h2
  · have : g ^ (2 : ℤ) = g⁻¹ := by
      rw [zpow_two, ← pow_two, eq_inv_iff_mul_eq_one, ← pow_succ, hg]
    exact this

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem burnsideJ49B_inv_zpowers {t w : G} (h : t * w * t⁻¹ = w⁻¹) {y : G}
    (hy : y ∈ Subgroup.zpowers w) : t * y * t⁻¹ = y⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, h, inv_zpow']
  rw [zpow_neg]

omit [Finite G] in
theorem mem_zpowers_of_mem_zpowers_ne_one {d z : G} (hd3 : d ^ 3 = 1) (hz : z ∈ Subgroup.zpowers d)
    (hz1 : z ≠ 1) : d ∈ Subgroup.zpowers z := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hd3' : d ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, hd3]
  have hk : k % 3 ≠ 0 := by
    intro h0
    apply hz1
    rw [zpow_eq_zpow_emod _ hd3', h0, zpow_zero]
  have hkk : (k * k) % 3 = 1 := by
    have : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h <;> rw [Int.mul_emod, h] <;> norm_num
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  rw [← zpow_mul, zpow_eq_zpow_emod _ hd3', hkk, zpow_one]

omit [Finite G] in
theorem vc_comm_zpow {k y : G} (hky : k * y = y * k) {a : G} (ha : a ∈ Subgroup.zpowers k) :
    a * y = y * a := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  exact ((show Commute k y from hky).zpow_left i).eq

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {H : Subgroup G}

theorem map_zpowers_subtype (y : H) : (Subgroup.zpowers y).map H.subtype = Subgroup.zpowers (y : G) := by
  rw [MonoidHom.map_zpowers]
  rfl

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {a : G} {b : G}

theorem not_mem_zpowers_of_inv (hbab : b * a * b⁻¹ = a⁻¹) (ha : a * a ≠ 1) :
    b ∉ Subgroup.zpowers a := by
  intro hb
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have h1 : a ^ i * a * (a ^ i)⁻¹ = a := by
    rw [(Commute.zpow_left (Commute.refl a) i).eq]
    group
  rw [h1] at hbab
  exact ha (eq_inv_iff_mul_eq_one.mp hbab)

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem conj_eq_inv_of_mem_zpowers_mul {a b z : X} (ha : a * a = 1) (hb : b * b = 1)
    (hz : z ∈ Subgroup.zpowers (a * b)) : a * z * a⁻¹ = z⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h1 : MulAut.conj a (a * b) = (a * b)⁻¹ := by
    rw [MulAut.conj_apply, mul_inv_rev, hai, hbi, ← mul_assoc, ha, one_mul]
  calc a * (a * b) ^ k * a⁻¹ = MulAut.conj a ((a * b) ^ k) := rfl
    _ = ((a * b) ^ k)⁻¹ := by rw [map_zpow, h1, inv_zpow]

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem shapeThree_mem_zpowers {a : X} (ha2 : a ^ 2 = 1) {b : X} (hb : b ∈ Subgroup.zpowers a) :
    b = 1 ∨ b = a := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  have h2 : a ^ (2 : ℤ) = 1 := by simpa using ha2
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, h2, one_zpow]
  · right
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem szh1c_syl_zpowers_comm (y : G) : ∀ a ∈ zpowers y, ∀ b ∈ zpowers y, a * b = b * a := by
  intro a ha b hb
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hb
  rw [← zpow_add, ← zpow_add, add_comm]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mul_self_of_mem_zpowers {t z : G} (ht : t * t = 1) (hz : z ∈ zpowers t) :
    z * z = 1 := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hz
  rw [← (Commute.refl t).mul_zpow, ht, one_zpow]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} {G' : Type} [Group G] [Group G']

theorem zpowers_map (φ : G ≃* G') (a : G) :
    zpowers (φ a) = (zpowers a).map φ.toMonoidHom :=
  (MonoidHom.map_zpowers φ.toMonoidHom a).symm

end

section

variable {C : Type*} {D : Type*} [Group C] [Group D]

theorem map_mem_zpowers_iff (e : C ≃* D) (a x : C) :
    e x ∈ Subgroup.zpowers (e a) ↔ x ∈ Subgroup.zpowers a := by
  simp only [Subgroup.mem_zpowers_iff, ← map_zpow, EmbeddingLike.apply_eq_iff_eq]

end

section

variable {G : Type*} [Group G]

theorem conj_eq_inv_of_mem_zpowers {x z w : G} (hz : x * z * x⁻¹ = z⁻¹)
    (hw : w ∈ Subgroup.zpowers z) : x * w * x⁻¹ = w⁻¹ := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
  have := map_zpow (MulAut.conj x) z m
  simp only [MulAut.conj_apply] at this
  rw [this, hz, inv_zpow]

theorem conj_mem_zpowers_mul {d x : G} (hd : d * d = 1) (hx : x * x = 1) {k : G}
    (hk : k ∈ Subgroup.zpowers (d * x)) : d * k * d ∈ Subgroup.zpowers (d * x) := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
  have hdinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  have hr : d * (d * x) * d⁻¹ = (d * x)⁻¹ := by
    rw [hdinv, mul_inv_rev, inv_eq_of_mul_eq_one_right hx, hdinv, ← mul_assoc, hd, one_mul]
  have key : d * (d * x) ^ n * d = ((d * x)⁻¹) ^ n := by
    rw [← hr, conj_zpow, hdinv]
  rw [key]
  exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) n

theorem inf_zpowers_eq_bot_of_pow_three {H : Subgroup G} {x : G} (hx3 : x ^ 3 = 1)
    (hx : x ∉ H) : H ⊓ Subgroup.zpowers x = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hyH, hyx⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hyx
  have hk : x ^ k = x ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
    rw [zpow_add, zpow_mul, show x ^ (3 : ℤ) = 1 by exact_mod_cast hx3, one_zpow, mul_one]
  rw [hk] at hyH ⊢
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · rw [h, zpow_zero]
    exact Subgroup.one_mem _
  · rw [h, zpow_one] at hyH
    exact absurd hyH hx
  · rw [h] at hyH
    exfalso
    apply hx
    have e : x = (x ^ (2 : ℤ))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← zpow_one_add]
      exact_mod_cast hx3
    rw [e]
    exact H.inv_mem hyH

end

section

variable {G : Type*} [Group G] [Finite G] {x : G}

omit [Finite G] in
theorem conj_zpowers_self {w : G} (hw : w ∈ Subgroup.zpowers x) : x * w * x⁻¹ = w := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
  rw [(Commute.self_zpow x m).eq]
  group

end

section

variable {G : Type} [Group G]

theorem centZ_conj_fix {g z c : G} (hgz : g * z = z * g) (hc : c ∈ Subgroup.zpowers z) :
    g * c * g⁻¹ = c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  have h : g * z * g⁻¹ = z := by
    rw [hgz]
    group
  rw [← conj_zpow, h]

theorem conj_mem_zpowers_of_commute {c y : G} (hyc : y * c = c * y) {g : G}
    (hg : g ∈ Subgroup.zpowers c) : y * g * y⁻¹ ∈ Subgroup.zpowers c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have : y * c ^ k * y⁻¹ = c ^ k := by
    have h1 : Commute y (c ^ k) := Commute.zpow_right (show Commute y c from hyc) k
    rw [mul_inv_eq_iff_eq_mul]
    exact h1.eq
  rw [this]
  exact Subgroup.zpow_mem_zpowers c k

theorem exists_zpowers_eq {A : Subgroup G} (hA : IsCyclic ↥A) :
    ∃ u : G, Subgroup.zpowers u = A := by
  obtain ⟨g, hg⟩ := hA.exists_generator
  refine ⟨g, le_antisymm (Subgroup.zpowers_le.mpr g.2) fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [← Subgroup.coe_zpow, hn]⟩

theorem le_normalizer_zpowers {X : Subgroup G} {w : G}
    (h : ∀ s ∈ X, s * w * s⁻¹ ∈ Subgroup.zpowers w) :
    X ≤ Subgroup.normalizer ((Subgroup.zpowers w : Subgroup G) : Set G) := by
  have hmap : ∀ s ∈ X, ∀ y ∈ Subgroup.zpowers w, s * y * s⁻¹ ∈ Subgroup.zpowers w := by
    intro s hs y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (h s hs)
    refine Subgroup.mem_zpowers_iff.mpr ⟨m * k, ?_⟩
    rw [zpow_mul, hm, ← conj_zpow]
  intro s hs
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · exact hmap s hs y
  · intro hy
    have := hmap s⁻¹ (X.inv_mem hs) _ hy
    simpa [mul_assoc] using this

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_zpowers_subtype {Bs : Subgroup G} {x : G} (hx : x ∈ Bs) {b : ↥Bs}
    (hb : (b : G) ∈ Subgroup.zpowers x) : b ∈ Subgroup.zpowers (⟨x, hx⟩ : ↥Bs) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩

end

section

variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem conclC_comm_zpowers {c x y : H} (hc : c * x = x * c) (hy : y ∈ Subgroup.zpowers x) :
    c * y = y * c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact ((show Commute c x from hc).zpow_right k).eq

end

section

variable {Q : Type*} [Group Q]

theorem exists_lt_three_pow_mul_eq_one {x y : Q} (hx3 : x ^ 3 = 1)
    (hy : y ∈ Subgroup.zpowers x) : ∃ k < 3, x ^ k * y = 1 := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (((-z) % 3).toNat : ℤ) + z = 3 * w := ⟨-((-z) / 3), by omega⟩
  refine ⟨((-z) % 3).toNat, by omega, ?_⟩
  rw [← zpow_natCast, ← zpow_add, hw, zpow_mul, zpow_ofNat, hx3, one_zpow]

theorem mem_zpowers_of_cube_of_cyclic [IsCyclic Q] {x y : Q} (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1)
    (hy3 : y ^ 3 = 1) : y ∈ Subgroup.zpowers x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hy1 : y = 1
  · rw [hy1]
    exact one_mem _
  have hox : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  have hoy : orderOf y = 3 := orderOf_eq_prime hy3 hy1
  have hfx : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hx3⟩
  have hfy : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hy3⟩
  have : Finite (Subgroup.zpowers x) := hfx.finite_zpowers
  have : Finite (Subgroup.zpowers y) := hfy.finite_zpowers
  have heq : Subgroup.zpowers y = Subgroup.zpowers x :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hox, hoy])
  rw [← heq]
  exact Subgroup.mem_zpowers y

end

section

variable {T : Type} [Group T] [Finite T]

omit [Finite T] in
theorem mem_zpowers_of_pow_three {x y : T} (hx : x ^ 3 = 1)
    (hy : y ∈ Subgroup.zpowers x) : y = 1 ∨ y = x ∨ y = x ^ 2 := by
  obtain ⟨i, rfl⟩ := hy
  have h3 : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx
  have hi : x ^ i = x ^ (i % 3) := zpow_eq_zpow_emod i h3
  have hlt : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  show x ^ i = 1 ∨ x ^ i = x ∨ x ^ i = x ^ 2
  rw [hi]
  rcases hlt with h | h | h <;> rw [h]
  · left; simp
  · right; left; simp
  · right; right; simp

end

section

universe u

lemma b6_coe_mem_zpowers {X : Type*} [Group X] (H : Subgroup X) {h c : H}
    (hc : c ∈ Subgroup.zpowers h) : (c : X) ∈ Subgroup.zpowers (h : X) := by
  have hm : (Subgroup.zpowers h).map H.subtype = Subgroup.zpowers (h : X) :=
    MonoidHom.map_zpowers H.subtype h
  rw [← hm, Subgroup.mem_map]
  exact ⟨c, hc, rfl⟩

theorem conj_eq_of_mem_zpowers_of_comm {G : Type*} [Group G] {t a d : G}
    (h : a * t = t * a) (hd : d ∈ Subgroup.zpowers t) : a * d * a⁻¹ = d := by
  have ha : t ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  have hd' : d ∈ Subgroup.centralizer ({a} : Set G) := (Subgroup.zpowers_le.2 ha) hd
  have hc : a * d = d * a := (Subgroup.mem_centralizer_iff.1 hd') a (Set.mem_singleton a)
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

theorem conj_eq_self_or_inv_of_mem_zpowers {G : Type*} [Group G] {t y : G}
    (ht3 : t ^ 3 = 1) (ht1 : t ≠ 1) (hy : y * t * y⁻¹ ∈ Subgroup.zpowers t) :
    y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hk' : y * t * y⁻¹ = t ^ k := hk.symm
  have hk1 : t ^ k ≠ 1 := by
    intro h
    have h1 : y * t * y⁻¹ = 1 := by rw [hk', h]
    have h2 : t = 1 := by
      have := congrArg (fun z => y⁻¹ * z * y) h1
      simpa [mul_assoc] using this
    exact ht1 h2
  have hred : t ^ k = t ^ (k % 3) := zpow_eq_zpow_emod' k ht3
  have hmod0 : k % 3 ≠ 0 := by
    intro h0
    apply hk1
    rw [hred, h0]
    norm_num
  set r : ℤ := k % 3 with hr
  have hr0 : r ≠ 0 := by simpa [hr] using hmod0
  have hrge : 0 ≤ r := by
    rw [hr]
    exact Int.emod_nonneg k (by norm_num)
  have hrlt : r < 3 := by
    rw [hr]
    exact Int.emod_lt_of_pos k (by norm_num)
  interval_cases r
  · exact absurd rfl hr0
  · left
    rw [hk', hred]
    simp
  · right
    have h2 : t ^ 2 = t⁻¹ := by
      have h : t * t ^ 2 = 1 := by rw [← pow_succ', ht3]
      exact (inv_eq_of_mul_eq_one_right h).symm
    rw [hk', hred]
    simpa [← hr] using h2

theorem deb_mem_zpowers_of {Γ : Type} [Group Γ] {x h : Γ}
    (hh : h = 1 ∨ h = x) : h ∈ Subgroup.zpowers x := by
  rcases hh with h1 | hx
  · rw [h1]; exact Subgroup.one_mem _
  · rw [hx]; exact Subgroup.mem_zpowers x

theorem e6TwoT31_map_zpowers {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) :
    (Subgroup.zpowers x).map f = Subgroup.zpowers (f x) := by
  apply le_antisymm
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers (f x)) k
  · rw [Subgroup.zpowers_le]
    exact ⟨x, Subgroup.mem_zpowers x, rfl⟩

theorem eq_of_mem_zpowers_of_mul_self {G : Type} [Group G] {g x : G} (hg : g * g = 1)
    (hx : x ∈ Subgroup.zpowers g) (hx1 : x ≠ 1) : x = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
  rw [← Int.emod_add_ediv_mul k 2, zpow_add, zpow_mul', h2, one_zpow, mul_one] at hx1 ⊢
  rcases Int.emod_two_eq k with h | h <;> rw [h] at hx1 ⊢
  · exact absurd (zpow_zero g) hx1
  · exact zpow_one g

theorem eq_or_of_mem_zpowers_two {G : Type*} [Group G] {s : G} (hs2 : s ^ 2 = 1) (hs1 : s ≠ 1)
    {a : G} (ha : a ∈ Subgroup.zpowers s) : a = 1 ∨ a = s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf s = 2 := orderOf_eq_prime hs2 hs1
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  rw [← zpow_mod_orderOf, ho]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    simp [h]
  · right
    simp [h]

theorem f4t_conj_mem_zpowers {G : Type} [Group G] {a c x : G}
    (hca : c * a * c⁻¹ ∈ Subgroup.zpowers a) (hx : x ∈ Subgroup.zpowers a) :
    c * x * c⁻¹ ∈ Subgroup.zpowers a := by
  have hmap : (Subgroup.zpowers a).map (MulAut.conj c).toMonoidHom ≤ Subgroup.zpowers a := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
    change (MulAut.conj c) a ∈ Subgroup.zpowers a
    rw [MulAut.conj_apply]
    exact hca
  have h1 : (MulAut.conj c).toMonoidHom x ∈ Subgroup.zpowers a :=
    hmap (Subgroup.mem_map_of_mem _ hx)
  change (MulAut.conj c) x ∈ Subgroup.zpowers a at h1
  rw [MulAut.conj_apply] at h1
  exact h1

theorem m42_zpowers_two {M : Type} [Group M] {x : M} (hx : x * x = 1) :
    ∀ y ∈ Subgroup.zpowers x, y = 1 ∨ y = x := by
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two, hx]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · left
    rw [hm, zpow_mul, h2, one_zpow]
  · right
    rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem m4_mem_normalizer_zpowers {G : Type} [Group G] {a b : G}
    (h : b * a * b⁻¹ ∈ Subgroup.zpowers a)
    (h' : b⁻¹ * a * b ∈ Subgroup.zpowers a) :
    b ∈ Subgroup.normalizer (Subgroup.zpowers a : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
    exact h
  · rw [Subgroup.zpowers_le, Subgroup.mem_map]
    refine ⟨b⁻¹ * a * b, h', ?_⟩
    change b * (b⁻¹ * a * b) * b⁻¹ = a
    group

theorem mul_ne_one_of_not_mem_zpowers {X : Type*} [Group X] {u₁ u₂ : X}
    (hu₂ : u₂ ^ 3 = 1) (hu₂z : u₂ ∉ Subgroup.zpowers u₁) :
    u₁ * u₂ ≠ 1 ∧ u₁ * u₂ ^ 2 ≠ 1 := by
  constructor
  · intro h
    apply hu₂z
    have hu₂eq : u₂ = u₁⁻¹ * (u₁ * u₂) := by group
    rw [hu₂eq, h, mul_one]
    exact Subgroup.mem_zpowers_iff.mpr ⟨-1, by simp⟩
  · intro h
    apply hu₂z
    have hb2 : u₂ ^ 2 ∈ Subgroup.zpowers u₁ := by
      have hb : u₂ ^ 2 = u₁⁻¹ := by
        have h' : u₁⁻¹ * (u₁ * u₂ ^ 2) = u₁⁻¹ := by rw [h, mul_one]
        simpa using h'
      rw [hb]
      exact Subgroup.mem_zpowers_iff.mpr ⟨-1, by simp⟩
    have hb : u₂ = (u₂ ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hu₂, one_mul, pow_one]
    rw [hb]
    exact Subgroup.pow_mem _ hb2 2

theorem not_mem_zpowers_of_forall_ne_pow_lt {G : Type*} [Group G] {x y : G} {p : ℕ}
    (hp : 0 < p) (hx : x ^ p = 1) (h : ∀ k < p, y ≠ x ^ k) : y ∉ Subgroup.zpowers x := by
  intro hy
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hy
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp
  have hnonneg : 0 ≤ i % (p : ℤ) := Int.emod_nonneg i hpos.ne'
  have hlt : i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos i hpos
  have hlt' : (i % (p : ℤ)).toNat < p := by
    rw [Int.toNat_lt hnonneg]
    exact hlt
  have hpow : x ^ i = x ^ (i % (p : ℤ)).toNat := by
    calc x ^ i = x ^ (i % (p : ℤ)) := zpow_eq_zpow_emod i (by rw [zpow_natCast]; exact hx)
      _ = x ^ (((i % (p : ℤ)).toNat) : ℤ) := by rw [Int.toNat_of_nonneg hnonneg]
      _ = x ^ (i % (p : ℤ)).toNat := zpow_natCast x _
  exact h _ hlt' (hi.symm.trans hpow)

theorem nsf_pow_conj {G : Type*} [Group G] {P : Subgroup G} {n : G} {k : ℤ}
    (hk : ∀ g ∈ P, n * g * n⁻¹ = g ^ k) (j : ℕ) :
    ∀ g ∈ P, n ^ j * g * (n ^ j)⁻¹ = g ^ (k ^ j) := by
  induction j with
  | zero => intro g _; simp
  | succ j ih =>
    intro g hg
    calc n ^ (j + 1) * g * (n ^ (j + 1))⁻¹ = n * (n ^ j * g * (n ^ j)⁻¹) * n⁻¹ := by group
      _ = n * g ^ (k ^ j) * n⁻¹ := by rw [ih g hg]
      _ = (n * g * n⁻¹) ^ (k ^ j) := by rw [conj_zpow]
      _ = (g ^ k) ^ (k ^ j) := by rw [hk g hg]
      _ = g ^ (k ^ (j + 1)) := by rw [← zpow_mul, pow_succ']

theorem w16g_conj_inv_of_mem_zpowers {G : Type*} [Group G] {J g : G}
    (hJ : J * g * J⁻¹ = g⁻¹) {x : G} (hx : x ∈ Subgroup.zpowers g) :
    J * x * J⁻¹ = x⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [← conj_zpow, hJ, inv_zpow]

lemma w1_mem_zpowers_subgroupOf {X : Type*} [Group X] (H : Subgroup X) {h c : H}
    (hc : (c : X) ∈ Subgroup.zpowers (h : X)) : c ∈ Subgroup.zpowers h := by
  have hm : (Subgroup.zpowers h).map H.subtype = Subgroup.zpowers (h : X) :=
    MonoidHom.map_zpowers H.subtype h
  rw [← hm, Subgroup.mem_map] at hc
  obtain ⟨c', hc', hcc'⟩ := hc
  rw [show c' = c from Subtype.ext hcc'] at hc'
  exact hc'

theorem zpowers_le_normalizer_of_comm {Y : Type*} [Group Y] {a b : Y} (hab : a * b = b * a) :
    Subgroup.zpowers b ≤ Subgroup.normalizer (Subgroup.zpowers a : Set Y) := by
  rw [Subgroup.zpowers_le]
  refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun h hh => ?_)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  exact ((show Commute a b from hab).zpow_left k).eq

theorem zpowers_three_cases {G : Type} [Group G] {x y : G} (hx : x ^ 3 = 1) (hx1 : x ≠ 1)
    (hy : y ∈ Subgroup.zpowers x) (hy1 : y ≠ 1) : y = x ∨ y = x⁻¹ := by
  classical
  have hord : orderOf x = 3 := orderOf_eq_prime hx hx1
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hx⟩
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, hord] at hy
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hn
  interval_cases n
  · rw [pow_zero] at hy1
    exact absurd rfl hy1
  · left; rw [pow_one]
  · right
    have h2 : x ^ 2 * x = 1 := by
      calc x ^ 2 * x = x ^ (2 + 1) := by rw [pow_add, pow_one]
        _ = x ^ 3 := by norm_num
        _ = 1 := hx
    exact eq_inv_of_mul_eq_one_left h2

theorem zpowers_zpow_eq_of_three {G : Type} [Group G] {g : G} (hg : g ^ 3 = 1) {k : ℤ}
    (hk : ¬ (3 : ℤ) ∣ k) : Subgroup.zpowers (g ^ k) = Subgroup.zpowers g := by
  have hg3 : g ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, _root_.zpow_natCast]
    exact hg
  have hk3 : k % 3 = 1 ∨ k % 3 = 2 := by
    have h0 : k % 3 ≠ 0 := fun h0 => hk (Int.dvd_of_emod_eq_zero h0)
    omega
  have hred : g ^ k = g ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
    rw [_root_.zpow_add, _root_.zpow_mul, hg3, _root_.one_zpow, mul_one]
  rcases hk3 with h | h
  · have hk1 : g ^ k = g := by rw [hred, h, _root_.zpow_one]
    rw [hk1]
  · have hk2 : g ^ k = g⁻¹ := by
      rw [hred, h]
      apply eq_inv_of_mul_eq_one_left
      rw [← hg]
      group
    rw [hk2, Subgroup.zpowers_inv]

section

open Subgroup
variable {G : Type} [Group G]

lemma mem_zpowers_iff_two {c : G} (hc : c * c = 1) :
    ∀ x : G, x ∈ zpowers c ↔ x = 1 ∨ x = c := by
  intro x
  constructor
  · intro hx
    rw [Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_mul, zpow_two, hc, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, hc, one_zpow, one_mul, zpow_one]
  · rintro (h | h)
    · rw [h]; exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers c

theorem mem_zpowers_val {H : Subgroup G} {c w : ↥H} (hw : w ∈ zpowers c) :
    (w : G) ∈ zpowers (c : G) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  exact ⟨i, by simp⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem f13_mem_normalizer_zpowers {u b : G} (hb : Commute b u) :
    b ∈ normalizer (zpowers u : Set G) := by
  have key : ∀ c : G, Commute c u → ∀ k : ℤ, c * u ^ k * c⁻¹ = u ^ k := by
    intro c hc k
    rw [mul_inv_eq_iff_eq_mul]
    exact (hc.zpow_right k).eq
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    rw [← hk, key b hb k]
    exact Subgroup.zpow_mem_zpowers u k
  · intro hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    have h2 : b⁻¹ * (b * h * b⁻¹) * b⁻¹⁻¹ = u ^ k := by
      rw [← hk]
      exact key b⁻¹ hb.inv_left k
    have h3 : h = b⁻¹ * (b * h * b⁻¹) * b⁻¹⁻¹ := by group
    rw [h3, h2]
    exact Subgroup.zpow_mem_zpowers u k

end

section

open Subgroup
variable {H : Type*} [Group H]

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem uc22p22r_zpowers_comm {x : H} : ∀ a ∈ zpowers x, ∀ b ∈ zpowers x, a * b = b * a := by
  intro a ha b hb
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp ha
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hb
  exact (Commute.zpow_zpow_self x m n).eq

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem conj_mem_zpowers_of_conj_mem {H : Subgroup X} {g b : X} (hb : g * b * g⁻¹ ∈ H) :
    ∀ c ∈ zpowers b, g * c * g⁻¹ ∈ H := by
  intro c hc
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hc
  rw [← conj_zpow]
  exact zpow_mem hb n

end

section

open scoped Pointwise
open Subgroup
variable {G : Type u} [Group G]

theorem coe_mem_zpowers_iff {J : Subgroup G} {a b : J} :
    (b : G) ∈ zpowers (a : G) ↔ b ∈ zpowers a := by
  have h := MonoidHom.map_zpowers J.subtype a
  change J.subtype b ∈ zpowers (J.subtype a) ↔ _
  rw [← h]
  exact mem_map_iff_mem J.subtype_injective

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem y57_zpow_eq_one_or {x y : G} (hy2 : y ^ 2 = 1) (hx : x ∈ zpowers y) :
    x = 1 ∨ x = y := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h2 : y ^ (2 : ℤ) = 1 := by simpa using hy2
  rw [zpow_eq_zpow_emod m h2]
  rcases Int.emod_two_eq_zero_or_one m with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem hallR_zpowers_comm {z x g : K} (h : z * x = x * z) (hg : g ∈ zpowers z) :
    g * x = x * g := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hg
  exact (Commute.zpow_left (show Commute z x from h) n).eq

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {x : G}

omit [Finite G] in
theorem y10x_mem_normalizer_zpowers {g x : G} (h1 : g * x * g⁻¹ ∈ Subgroup.zpowers x)
    (h2 : g⁻¹ * x * g⁻¹⁻¹ ∈ Subgroup.zpowers x) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
  have fwd : ∀ g' : G, g' * x * g'⁻¹ ∈ Subgroup.zpowers x →
      ∀ w ∈ Subgroup.zpowers x, g' * w * g'⁻¹ ∈ Subgroup.zpowers x := by
    intro g' hg' w hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    rw [← conj_zpow]
    exact Subgroup.zpow_mem _ hg' k
  rw [Subgroup.mem_normalizer_iff]
  intro w
  constructor
  · exact fwd g h1 w
  · intro hw
    have := fwd g⁻¹ h2 _ hw
    have e : g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w := by group
    rwa [e] at this

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem c23_eq_of_mem_zpowers {w x : G} (hw2 : w ^ 2 = 1) (hx : x ∈ Subgroup.zpowers w)
    (hx1 : x ≠ 1) : x = w := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · exfalso
    apply hx1
    rw [zpow_mul]
    simp [hw2]
  · rw [zpow_add, zpow_mul]
    simp [hw2]

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem gomiTA_zpowers_subgroupOf {Y : Subgroup G} {c : G} (hc : c ∈ Y) :
    Subgroup.zpowers (⟨c, hc⟩ : ↥Y) = (Subgroup.zpowers c).subgroupOf Y := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

end

section

variable {G : Type*} [Group G]

theorem commute_zpowers_left {x : G} {K : Subgroup G} (hx : ∀ y ∈ K, x * y = y * x) :
    ∀ z ∈ Subgroup.zpowers x, ∀ y ∈ K, z * y = y * z := by
  intro z hz y hy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact (Commute.zpow_left (show Commute x y from hx y hy) i).eq

end

section

variable {G : Type} [Group G]

theorem z1_ne_one {z v : G} (hv : v ∉ Subgroup.zpowers z) : v ≠ 1 := by
  rintro rfl
  exact hv (Subgroup.one_mem _)

end

end

end CFSG

end

namespace CFSG.ComponentClassification.GSThmB.E6
open CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Tim79a.twZR_inf_zpowers_eq_bot {A : Subgroup G} {w : G} (hw : w * w = 1) (hwA : w ∉ A) :
    A ⊓ zpowers w = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rcases eq_one_or_eq_of_mem_zpowers_of_mul_self hw (mem_inf.mp hy).2 with rfl | rfl
  · exact one_mem _
  · exact absurd (mem_inf.mp hy).1 hwA

end CFSG.ComponentClassification.GSThmB.E6

namespace CFSG.StandardType.RCKK1II

public theorem rckp5_comm_of_mem_zpowers {G : Type} [Group G] {v₁ v₂ : G}
    (h₁ : v₁ * v₁ = 1) (h₁₂ : v₁ * v₂ = v₂ * v₁) :
    ∀ h ∈ Subgroup.zpowers v₁, h * v₂ = v₂ * h := by
  intro h hh
  rcases eq_one_or_eq_of_mem_zpowers_of_mul_self h₁ hh with rfl | rfl
  · simp
  · exact h₁₂

end CFSG.StandardType.RCKK1II

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.ZA628
open Subgroup
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem fiveInv_mul_self {t x : K} (ht2 : t ^ 2 = 1) (hx : x ∈ zpowers t) : x * x = 1 := by
  rcases eq_one_or_eq_of_mem_zpowers_of_sq ht2 hx with rfl | rfl
  · simp
  · simpa [pow_two] using ht2

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.ZA628

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.ZA628
open Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem fiveInv_inv_eq {t x : K} (ht2 : t ^ 2 = 1) (hx : x ∈ zpowers t) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (fiveInv_mul_self ht2 hx)

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.SmallRank.ZA628
