module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.NormNum.Prime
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
public import Init.Data.Nat.Gcd
public import Init.Data.Zero
public import Init.Ext
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Abelianization.Finite`

Lemmas about notions from `Mathlib.GroupTheory.Abelianization.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem apply_eq_self_of_card_center {X : Type*} [Group X] [Finite X]
    (hZ : Nat.card (Subgroup.center X) = 3) {τ : MulAut X} (hτ : τ ^ 3 = 1) {z : X}
    (hz : z ∈ Subgroup.center X) : τ z = z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hz1 : z = 1
  · rw [hz1, map_one]
  have hz3 : z ^ 3 = 1 := by
    have h1 := orderOf_dvd_natCard (⟨z, hz⟩ : Subgroup.center X)
    rw [hZ, Subgroup.orderOf_mk] at h1
    exact orderOf_dvd_iff_pow_eq_one.mp h1
  have hzp : Subgroup.zpowers z = Subgroup.center X := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) ?_
    rw [hZ, Nat.card_zpowers, orderOf_eq_prime hz3 hz1]
  have hτz : τ z ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro w
    have h1 := hz (τ.symm w)
    calc w * τ z = τ (τ.symm w) * τ z := by rw [MulEquiv.apply_symm_apply]
      _ = τ (τ.symm w * z) := by rw [map_mul]
      _ = τ (z * τ.symm w) := by rw [h1]
      _ = τ z * w := by rw [map_mul, MulEquiv.apply_symm_apply]
  rw [← hzp] at hτz
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτz
  have hz3' : z ^ (3 : ℤ) = 1 := by exact_mod_cast hz3
  rw [zpow_eq_zpow_emod k hz3'] at hk
  have hk' : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk' with hk' | hk' | hk' <;> rw [hk'] at hk
  · exfalso
    apply hz1
    rw [zpow_zero] at hk
    exact τ.injective (by rw [← hk, map_one])
  · rw [zpow_one] at hk
    exact hk.symm
  · exfalso
    have e1 : τ z = z ^ 2 := by rw [← hk]; norm_cast
    have e2 : τ (τ z) = z := by
      rw [e1, map_pow, e1, ← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hz3, one_mul,
        pow_one]
    have e3 : (τ ^ 3) z = τ (τ (τ z)) := by
      rw [pow_succ, pow_two, MulAut.mul_apply, MulAut.mul_apply]
    rw [hτ, MulAut.one_apply, e2, e1] at e3
    apply hz1
    have e4 : z * z = z * 1 := by rw [mul_one, ← pow_two]; exact e3.symm
    exact mul_left_cancel e4

theorem card_carrier_mul_card_centralizer {G : Type*} [Group G] [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card (Subgroup.centralizer {g}) = Nat.card G := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv

theorem card_cen_cen_conj {G : Type*} [Group G] (g x k : G) :
    Nat.card ↥(Subgroup.centralizer ({g * x * g⁻¹} : Set G) ⊓
        Subgroup.centralizer ({k} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({x} : Set G) ⊓
        Subgroup.centralizer ({g⁻¹ * k * g} : Set G)) := by
  have fwd : ∀ y : G, y ∈ Subgroup.centralizer ({g * x * g⁻¹} : Set G) ⊓
      Subgroup.centralizer ({k} : Set G) → g⁻¹ * y * g ∈ Subgroup.centralizer ({x} : Set G) ⊓
      Subgroup.centralizer ({g⁻¹ * k * g} : Set G) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hy
    have h1' := Subgroup.mem_centralizer_singleton_iff.1 h1
    have h2' := Subgroup.mem_centralizer_singleton_iff.1 h2
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_,
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    · calc g⁻¹ * y * g * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * x * g⁻¹) * y) * g := by rw [h1']
        _ = x * (g⁻¹ * y * g) := by group
    · calc g⁻¹ * y * g * (g⁻¹ * k * g) = g⁻¹ * (y * k) * g := by group
        _ = g⁻¹ * (k * y) * g := by rw [h2']
        _ = g⁻¹ * k * g * (g⁻¹ * y * g) := by group
  have bwd : ∀ y : G, y ∈ Subgroup.centralizer ({x} : Set G) ⊓
      Subgroup.centralizer ({g⁻¹ * k * g} : Set G) → g * y * g⁻¹ ∈
      Subgroup.centralizer ({g * x * g⁻¹} : Set G) ⊓ Subgroup.centralizer ({k} : Set G) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hy
    have h1' := Subgroup.mem_centralizer_singleton_iff.1 h1
    have h2' := Subgroup.mem_centralizer_singleton_iff.1 h2
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_,
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    · calc g * y * g⁻¹ * (g * x * g⁻¹) = g * (y * x) * g⁻¹ := by group
        _ = g * (x * y) * g⁻¹ := by rw [h1']
        _ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
    · calc g * y * g⁻¹ * k = g * (y * (g⁻¹ * k * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * k * g) * y) * g⁻¹ := by rw [h2']
        _ = k * (g * y * g⁻¹) := by group
  exact Nat.card_congr
    { toFun := fun y => ⟨g⁻¹ * y.1 * g, fwd y.1 y.2⟩
      invFun := fun y => ⟨g * y.1 * g⁻¹, bwd y.1 y.2⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group) }

theorem card_cent_inf_mulEquiv {K K' : Type*} [Group K] [Group K'] (e : K ≃* K') (a b : K) :
    Nat.card ↥(Subgroup.centralizer ({e a} : Set K') ⊓ Subgroup.centralizer ({e b} : Set K')) =
      Nat.card ↥(Subgroup.centralizer ({a} : Set K) ⊓ Subgroup.centralizer ({b} : Set K)) := by
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)).symm
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  exact ⟨fun h => ⟨h.1.map e, h.2.map e⟩,
    fun h => ⟨h.1.of_map e.injective, h.2.of_map e.injective⟩⟩

open Subgroup in
theorem card_cent_map {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (g : G) :
    Nat.card ↥(f.range ⊓ centralizer ({f g} : Set H)) =
      Nat.card ↥(centralizer ({g} : Set G)) := by
  have e : (centralizer ({g} : Set G)).map f = f.range ⊓ centralizer ({f g} : Set H) := by
    ext y
    simp only [mem_map, mem_inf, MonoidHom.mem_range, mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx.map f⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, hf ?_, rfl⟩
      rw [map_mul, map_mul]
      exact hx
  rw [← e, Subgroup.card_map_of_injective hf]

theorem card_center_eq_card_inf_centralizer {Y : Type*} [Group Y] (K : Subgroup Y) :
    Nat.card (Subgroup.center ↥K) =
      Nat.card (K ⊓ Subgroup.centralizer (K : Set Y) : Subgroup Y) := by
  have h : (Subgroup.center ↥K).map K.subtype = K ⊓ Subgroup.centralizer (K : Set Y) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2, Subgroup.mem_centralizer_iff.mpr fun k hk => ?_⟩
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨k, hk⟩)
    · rintro ⟨hyK, hyC⟩
      refine ⟨⟨y, hyK⟩, Subgroup.mem_center_iff.mpr fun k => Subtype.ext ?_, rfl⟩
      exact Subgroup.mem_centralizer_iff.mp hyC k k.2
  rw [← h, Subgroup.card_map_of_injective K.subtype_injective]

theorem card_center_eq_three {Q : Type*} [Group Q] [Finite Q] (hc : Nat.card Q = 27)
    (hna : ¬ ∀ a c : Q, a * c = c * a) : Nat.card (Subgroup.center Q) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 Q := IsPGroup.of_card (n := 3) (by simpa using hc)
  have hQnt : Nontrivial Q := by
    refine Finite.one_lt_card_iff_nontrivial.1 ?_
    rw [hc]; norm_num
  have hnt : Nontrivial (Subgroup.center Q) := hp.center_nontrivial
  have hdvd : Nat.card (Subgroup.center Q) ∣ 3 ^ 3 := by
    have := Subgroup.card_subgroup_dvd_card (Subgroup.center Q)
    rwa [hc] at this
  obtain ⟨i, hi, hZ⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdvd
  have h1 : 1 < Nat.card (Subgroup.center Q) := Finite.one_lt_card
  interval_cases i
  · rw [pow_zero] at hZ; omega
  · simpa using hZ
  · exfalso
    apply hna
    have hcard : Nat.card (Q ⧸ Subgroup.center Q) = 3 := by
      have h := (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q))
      rw [hc, hZ] at h
      omega
    have : IsCyclic (Q ⧸ Subgroup.center Q) := isCyclic_of_prime_card hcard
    exact (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (Subgroup.center Q))
      (by simp)).is_comm.comm
  · exfalso
    apply hna
    have : Subgroup.center Q = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hZ, hc]; norm_num
    intro a c
    have ha : a ∈ Subgroup.center Q := by rw [this]; trivial
    exact ((Subgroup.mem_center_iff.1 ha) c).symm

theorem card_center_map {G H : Type*} [Group G] [Group H] (φ : G ≃* H) (J : Subgroup G) :
    Nat.card (Subgroup.center ↥(J.map φ.toMonoidHom)) = Nat.card (Subgroup.center ↥J) :=
  (Nat.card_congr (Subgroup.centerCongr (φ.subgroupMap J)).toEquiv).symm

theorem card_center_map_conj {G : Type} [Group G] (K : Subgroup G) (g : G) :
    Nat.card ↥(Subgroup.center ↥(K.map (MulAut.conj g).toMonoidHom)) =
      Nat.card ↥(Subgroup.center ↥K) :=
  (Nat.card_congr (Subgroup.centerCongr (K.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective)).toEquiv).symm

theorem card_center_top (G : Type) [Group G] :
    Nat.card ↥(Subgroup.center ↥(⊤ : Subgroup G)) = Nat.card ↥(Subgroup.center G) :=
  Nat.card_congr (Subgroup.centerCongr Subgroup.topEquiv).toEquiv

theorem card_center_transfer {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (Subgroup.center A) = Nat.card (Subgroup.center B) :=
  Nat.card_congr (Subgroup.centerCongr e).toEquiv

open Subgroup in
theorem card_centralizer_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) (a : A) :
    Nat.card (centralizer ({a} : Set A)) = Nat.card (centralizer ({e a} : Set B)) := by
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun c => ?_)
  simp only [mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  exact (commute_map_iff e.injective).symm

theorem card_centralizer_conj24650 {H : Type*} [Group H] (t g : H) :
    Nat.card (Subgroup.centralizer ({g * t * g⁻¹} : Set H)) =
      Nat.card (Subgroup.centralizer ({t} : Set H)) := by
  have h : (Subgroup.centralizer ({t} : Set H)).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer ({g * t * g⁻¹} : Set H) := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      calc g * y * g⁻¹ * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
        _ = g * (t * y) * g⁻¹ := by rw [hy]
        _ = g * t * g⁻¹ * (g * y * g⁻¹) := by group
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by group⟩
      calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx]
        _ = t * (g⁻¹ * x * g) := by group
  rw [← h]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem card_centralizer_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nat.card (Subgroup.centralizer ({e x} : Set H)) = Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g => ?_)).symm
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  exact (commute_map_iff e.injective).symm

theorem card_centralizer_inf_conj_mem {G₀ : Type*} [Group G₀] (K : Subgroup G₀) {c : G₀}
    (hc : c ∈ K) (x : G₀) :
    Nat.card ↥(Subgroup.centralizer ({c * x * c⁻¹} : Set G₀) ⊓ K) =
      Nat.card ↥(Subgroup.centralizer ({x} : Set G₀) ⊓ K) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨c⁻¹ * y * c, ?_⟩
      invFun := fun y => ⟨c * y * c⁻¹, ?_⟩
      left_inv := fun y => Subtype.ext (by simp only; group)
      right_inv := fun y => Subtype.ext (by simp only; group) }
  · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 y.2
    refine Subgroup.mem_inf.2 ⟨?_, K.mul_mem (K.mul_mem (K.inv_mem hc) h2) hc⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at h1 ⊢
    calc c⁻¹ * (y : G₀) * c * x = c⁻¹ * ((y : G₀) * (c * x * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * x * c⁻¹) * (y : G₀)) * c := by rw [h1]
      _ = x * (c⁻¹ * (y : G₀) * c) := by group
  · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 y.2
    refine Subgroup.mem_inf.2 ⟨?_, K.mul_mem (K.mul_mem hc h2) (K.inv_mem hc)⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at h1 ⊢
    calc c * (y : G₀) * c⁻¹ * (c * x * c⁻¹) = c * ((y : G₀) * x) * c⁻¹ := by group
      _ = c * (x * (y : G₀)) * c⁻¹ := by rw [h1]
      _ = c * x * c⁻¹ * (c * (y : G₀) * c⁻¹) := by group

open Subgroup in
theorem card_centralizer_inf_subtype {G : Type*} [Group G] (K : Subgroup G) (a b : K) :
    Nat.card ↥(centralizer ({a} : Set K) ⊓ centralizer ({b} : Set K)) =
      Nat.card ↥(K ⊓ centralizer {(a : G)} ⊓ centralizer {(b : G)}) := by
  have h : (centralizer ({a} : Set K) ⊓ centralizer ({b} : Set K)).map K.subtype =
      K ⊓ centralizer {(a : G)} ⊓ centralizer {(b : G)} := by
    ext y
    simp only [mem_map, mem_inf, mem_centralizer_singleton_iff, coe_subtype]
    constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      exact ⟨⟨x.2, congrArg Subtype.val hxa⟩, congrArg Subtype.val hxb⟩
    · rintro ⟨⟨hyK, hya⟩, hyb⟩
      exact ⟨⟨y, hyK⟩, ⟨Subtype.ext hya, Subtype.ext hyb⟩, rfl⟩
  rw [← h, Subgroup.card_map_of_injective K.subtype_injective]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem card_centralizer_inv_mul_mul {X : Type*} [Group X] (a h : X) :
    Nat.card (centralizer {h⁻¹ * a * h}) = Nat.card (centralizer {a}) := by
  have e : (centralizer {h⁻¹ * a * h} : Subgroup X) = (centralizer {a}).map
      (MulAut.conj h⁻¹).toMonoidHom := by
    ext g
    simp only [mem_centralizer_singleton_iff, mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
    constructor
    · intro hg
      refine ⟨h * g * h⁻¹, ?_, by group⟩
      calc h * g * h⁻¹ * a = h * (g * (h⁻¹ * a * h)) * h⁻¹ := by group
        _ = h * ((h⁻¹ * a * h) * g) * h⁻¹ := by rw [hg]
        _ = a * (h * g * h⁻¹) := by group
    · rintro ⟨y, hy, rfl⟩
      calc h⁻¹ * y * h * (h⁻¹ * a * h) = h⁻¹ * (y * a) * h := by group
        _ = h⁻¹ * (a * y) * h := by rw [hy]
        _ = h⁻¹ * a * h * (h⁻¹ * y * h) := by group
  rw [e, Subgroup.card_map_of_injective (MulAut.conj h⁻¹).injective]

open Subgroup in
theorem card_centralizer_inv_mul_mul_eq {G : Type} [Group G] (x g : G) :
    Nat.card (centralizer ({g⁻¹ * x * g} : Set G)) = Nat.card (centralizer ({x} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv fun y => ?_)
  simp only [mem_centralizer_singleton_iff, MulAut.conj_apply, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv]
  constructor
  · intro h
    calc g * y * g⁻¹ * x = g * (y * (g⁻¹ * x * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * x * g) * y) * g⁻¹ := by rw [h]
      _ = x * (g * y * g⁻¹) := by group
  · intro h
    calc y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [h]
      _ = (g⁻¹ * x * g) * y := by group

theorem card_centralizer_lt_of_center {G : Type} [Group G] [Finite G]
    (hZ : Subgroup.center G = ⊥) {c : G} (hc1 : c ≠ 1) :
    Nat.card ↥(Subgroup.centralizer ({c} : Set G)) < Nat.card G := by
  have hne : Subgroup.centralizer ({c} : Set G) ≠ ⊤ := by
    intro htop
    apply hc1
    have hcZ : c ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g =>
      Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top g)
    rwa [hZ, Subgroup.mem_bot] at hcZ
  have h3 := Subgroup.card_le_card_group (Subgroup.centralizer ({c} : Set G))
  have h4 : Nat.card ↥(Subgroup.centralizer ({c} : Set G)) ≠ Nat.card G :=
    fun h => hne ((Subgroup.card_eq_iff_eq_top _).mp h)
  omega

theorem card_centralizer_mk {G : Type*} [Group G] {H : Subgroup G} {t : G} (ht : t ∈ H) :
    Nat.card (Subgroup.centralizer ({⟨t, ht⟩} : Set H)) =
      Nat.card ↥(H ⊓ Subgroup.centralizer ({t} : Set G)) := by
  rw [← Subgroup.card_map_of_injective H.subtype_injective]
  have e : (Subgroup.centralizer ({⟨t, ht⟩} : Set H)).map H.subtype =
      H ⊓ Subgroup.centralizer ({t} : Set G) := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, by simpa using congrArg Subtype.val hx⟩
    · rintro ⟨hg, hc⟩
      exact ⟨⟨g, hg⟩, Subtype.ext (by simpa using hc), rfl⟩
  rw [e]

theorem card_centralizer_mulAut {G : Type*} [Group G] (α : MulAut G) (x : G) :
    Nat.card (Subgroup.centralizer ({α x} : Set G)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨α.symm g.1, ?_⟩
      invFun := fun g => ⟨α g.1, ?_⟩
      left_inv := fun g => Subtype.ext (by simp)
      right_inv := fun g => Subtype.ext (by simp) }
  · have h := Subgroup.mem_centralizer_singleton_iff.1 g.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply α.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact h
  · have h := Subgroup.mem_centralizer_singleton_iff.1 g.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact h.map α

open Subgroup in
theorem card_centralizer_mulEquiv_ex {A B : Type} [Group A] [Group B] (e : A ≃* B) (a : A) :
    Nat.card (centralizer ({a} : Set A)) = Nat.card (centralizer ({e a} : Set B)) :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => by
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    show x * a = a * x ↔ e x * e a = e a * e x
    rw [← map_mul, ← map_mul, e.injective.eq_iff])

open Subgroup in
set_option linter.unusedSectionVars false in
theorem card_centralizer_one {A : Type*} [Group A] :
    Nat.card (centralizer ({1} : Set A)) = Nat.card A := by
  have : centralizer ({1} : Set A) = ⊤ :=
    eq_top_iff.2 fun g _ => mem_centralizer_singleton_iff.2 (by simp)
  rw [this, Subgroup.card_top]

theorem card_centralizer_singleton {G : Type*} [Group G] {C : Subgroup G} (u : C) :
    Nat.card (Subgroup.centralizer ({u} : Set C)) =
      Nat.card (C ⊓ Subgroup.centralizer ({(u : G)} : Set G) : Subgroup G) := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun k => ⟨(k.1 : G), k.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp k.2))⟩
      invFun := fun m => ⟨⟨m.1, m.2.1⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp m.2.2))⟩
      left_inv := fun k => rfl
      right_inv := fun m => rfl }

open Subgroup in
theorem card_centralizer_sub {X : Type} [Group X] (M : Subgroup X) (j : ↥M) :
    Nat.card (centralizer ({j} : Set ↥M)) =
      Nat.card ↥(centralizer ({(j : X)} : Set X) ⊓ M) := by
  have e : centralizer ({j} : Set ↥M) =
      (centralizer ({(j : X)} : Set X) ⊓ M).subgroupOf M := by
    ext y
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      exact ⟨congrArg Subtype.val h, y.2⟩
    · rintro ⟨h, -⟩
      exact Subtype.ext h
  rw [e]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv

open Subgroup in
theorem card_centralizer_subgroup {M : Type*} [Group M] (H : Subgroup M) (a : H) :
    Nat.card (centralizer ({a} : Set H)) = Nat.card ↥(H ⊓ centralizer ({(a : M)} : Set M)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1, g.1.2, mem_centralizer_singleton_iff.mpr ?_⟩
      invFun := fun g => ⟨⟨g.1, g.2.1⟩, mem_centralizer_singleton_iff.mpr (Subtype.ext ?_)⟩
      left_inv := fun g => rfl
      right_inv := fun g => rfl }
  · exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp g.2)
  · exact mem_centralizer_singleton_iff.mp g.2.2

open scoped commutatorElement in
open Subgroup in
set_option linter.unusedSectionVars false in
theorem card_centralizer_subgroupOf {G : Type} [Group G] {L K : Subgroup G} (hKL : K ≤ L) :
    Nat.card ↥(centralizer ((K.subgroupOf L : Subgroup ↥L) : Set ↥L)) =
      Nat.card ↥(L ⊓ centralizer (K : Set G)) := by
  have h : (centralizer ((K.subgroupOf L : Subgroup ↥L) : Set ↥L)).map L.subtype =
      L ⊓ centralizer (K : Set G) := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.coe_subtype, mem_centralizer_iff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun k hk => ?_⟩
      have := hy ⟨k, hKL hk⟩ (by simpa [mem_subgroupOf] using hk)
      exact congrArg Subtype.val this
    · rintro ⟨hxL, hx⟩
      refine ⟨⟨x, hxL⟩, fun k hk => ?_, rfl⟩
      exact Subtype.ext (hx k (mem_subgroupOf.1 hk))
  rw [← h, Subgroup.card_map_of_injective L.subtype_injective]

theorem card_centralizer_subgroup_dvd {X : Type*} [Group X] [Finite X] (L : Subgroup X) (a : L) :
    Nat.card (Subgroup.centralizer ({a} : Set L)) ∣
      Nat.card (Subgroup.centralizer ({(a : X)} : Set X)) := by
  classical
  have hle : (Subgroup.centralizer ({a} : Set L)).map L.subtype ≤
      Subgroup.centralizer ({(a : X)} : Set X) := by
    rintro _ ⟨c, hc, rfl⟩
    have hc' : c * a = a * c := Subgroup.mem_centralizer_singleton_iff.1 hc
    exact Subgroup.mem_centralizer_singleton_iff.2 (congrArg Subtype.val hc')
  have h1 := Subgroup.card_dvd_of_le hle
  rwa [Subgroup.card_map_of_injective L.subtype_injective] at h1

theorem card_centralizer_subgroup_eq {G₀ : Type*} [Group G₀] (P : Subgroup G₀) (s : ↥P) :
    Nat.card (Subgroup.centralizer ({s} : Set ↥P)) =
      Nat.card ↥(Subgroup.centralizer ({(s : G₀)} : Set G₀) ⊓ P) := by
  refine Nat.card_congr
    { toFun := fun c => ⟨((c : ↥P) : G₀), Subgroup.mem_inf.2 ⟨?_, (c : ↥P).2⟩⟩
      invFun := fun c => ⟨⟨c, (Subgroup.mem_inf.1 c.2).2⟩, ?_⟩
      left_inv := fun c => rfl
      right_inv := fun c => rfl }
  · have h := Subgroup.mem_centralizer_singleton_iff.1 c.2
    exact Subgroup.mem_centralizer_singleton_iff.2 (congrArg Subtype.val h)
  · exact Subgroup.mem_centralizer_singleton_iff.2
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 c.2).1))

theorem card_conjClass_carrier_mul_card_centralizer {G : Type} [Group G] [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card (Subgroup.centralizer {g}) = Nat.card G := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv

open scoped commutatorElement in
open Subgroup in
theorem card_conj_class {n : ℕ} {P : Subgroup (Equiv.Perm (Fin n))} {X k : Equiv.Perm (Fin n)}
    (hX3 : X ^ 3 = 1) (hk : k ∈ P) {e : ℕ} (he : e = 1 ∨ e = 2) :
    Nat.card ↥(centralizer {k * X ^ e * k⁻¹} ⊓ P) = Nat.card ↥(centralizer {X} ⊓ P) := by
  have hXe : (X ^ e) ^ e = X := by
    rcases he with rfl | rfl
    · simp
    · calc (X ^ 2) ^ 2 = X ^ 3 * X := by group
        _ = X := by rw [hX3, one_mul]
  have hmap : (centralizer {X} ⊓ P).map (MulAut.conj k).toMonoidHom =
      centralizer {k * X ^ e * k⁻¹} ⊓ P := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨z, ⟨hzc, hzP⟩, rfl⟩
      have hz : z * X ^ e = X ^ e * z := (Commute.pow_right (show Commute z X from hzc) e).eq
      refine ⟨?_, P.mul_mem (P.mul_mem hk hzP) (P.inv_mem hk)⟩
      calc k * z * k⁻¹ * (k * X ^ e * k⁻¹) = k * (z * X ^ e) * k⁻¹ := by group
        _ = k * (X ^ e * z) * k⁻¹ := by rw [hz]
        _ = k * X ^ e * k⁻¹ * (k * z * k⁻¹) := by group
    · rintro ⟨hyc, hyP⟩
      refine ⟨k⁻¹ * y * k, ⟨?_, P.mul_mem (P.mul_mem (P.inv_mem hk) hyP) hk⟩, by group⟩
      have h1 : k⁻¹ * y * k * X ^ e = X ^ e * (k⁻¹ * y * k) := by
        calc k⁻¹ * y * k * X ^ e = k⁻¹ * (y * (k * X ^ e * k⁻¹)) * k := by group
          _ = k⁻¹ * ((k * X ^ e * k⁻¹) * y) * k := by rw [hyc]
          _ = X ^ e * (k⁻¹ * y * k) := by group
      have h2 : (Commute (k⁻¹ * y * k) (X ^ e)) := h1
      have h3 := Commute.pow_right h2 e
      rw [hXe] at h3
      exact h3.eq
  rw [← hmap, Subgroup.card_map_of_injective (MulAut.conj k).injective]

theorem card_dvd_card_mulAut {Y : Type*} [Group Y]
    (hZ : Subgroup.center Y = ⊥) : Nat.card Y ∣ Nat.card (MulAut Y) := by
  refine Subgroup.card_dvd_of_injective (MulAut.conj : Y →* MulAut Y) fun a b hab => ?_
  have h : ∀ x : Y, a * x * a⁻¹ = b * x * b⁻¹ := fun x => by
    have := congrArg (fun φ : MulAut Y => φ x) hab
    simpa only [MulAut.conj_apply] using this
  have hc : b⁻¹ * a ∈ Subgroup.center Y := by
    rw [Subgroup.mem_center_iff]
    intro g
    calc g * (b⁻¹ * a) = b⁻¹ * (b * g * b⁻¹) * a := by group
      _ = b⁻¹ * (a * g * a⁻¹) * a := by rw [← h g]
      _ = b⁻¹ * a * g := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact (inv_mul_eq_one.1 hc).symm

theorem card_inf_centralizer_conj_normal {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (g a : H) :
    Nat.card (K ⊓ Subgroup.centralizer ({g * a * g⁻¹} : Set H) : Subgroup H) =
      Nat.card (K ⊓ Subgroup.centralizer ({a} : Set H) : Subgroup H) := by
  refine Nat.card_congr ((MulAut.conj g⁻¹).toEquiv.subtypeEquiv fun y => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, inv_inv,
    Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨hK, hc⟩
    refine ⟨by simpa using (inferInstance : K.Normal).conj_mem _ hK g⁻¹, ?_⟩
    calc g⁻¹ * y * g * a = g⁻¹ * (y * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * a * g⁻¹) * y) * g := by rw [hc]
      _ = a * (g⁻¹ * y * g) := by group
  · rintro ⟨hK, hc⟩
    refine ⟨?_, ?_⟩
    · have := (inferInstance : K.Normal).conj_mem _ hK g
      simpa [mul_assoc] using this
    · calc y * (g * a * g⁻¹) = g * ((g⁻¹ * y * g) * a) * g⁻¹ := by group
        _ = g * (a * (g⁻¹ * y * g)) * g⁻¹ := by rw [hc]
        _ = g * a * g⁻¹ * y := by group

theorem card_inf_centralizer_conj_normalizing {G : Type*} [Group G] {H : Subgroup G} {t : G}
    (ht : ∀ x ∈ H, t * x * t⁻¹ ∈ H) (ht' : ∀ x ∈ H, t⁻¹ * x * t ∈ H) (z : G) :
    Nat.card ↥(H ⊓ Subgroup.centralizer ({t * z * t⁻¹} : Set G)) =
      Nat.card ↥(H ⊓ Subgroup.centralizer ({z} : Set G)) := by
  have hmap : (H ⊓ Subgroup.centralizer ({z} : Set G)).map (MulAut.conj t).toMonoidHom =
      H ⊓ Subgroup.centralizer ({t * z * t⁻¹} : Set G) := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, ⟨hyH, hyz⟩, rfl⟩
      refine ⟨ht y hyH, ?_⟩
      calc t * y * t⁻¹ * (t * z * t⁻¹) = t * (y * z) * t⁻¹ := by group
        _ = t * (z * y) * t⁻¹ := by rw [hyz]
        _ = _ := by group
    · rintro ⟨hxH, hxz⟩
      refine ⟨t⁻¹ * x * t, ⟨ht' x hxH, ?_⟩, by group⟩
      calc t⁻¹ * x * t * z = t⁻¹ * (x * (t * z * t⁻¹)) * t := by group
        _ = t⁻¹ * ((t * z * t⁻¹) * x) * t := by rw [hxz]
        _ = _ := by group
  rw [← hmap]
  exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj t).injective).toEquiv).symm

theorem card_inf_centralizer_eq_card_center {Y : Type*} [Group Y] (X : Subgroup Y) :
    Nat.card ↥(X ⊓ Subgroup.centralizer (X : Set Y)) = Nat.card ↥(Subgroup.center ↥X) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, Subgroup.mem_center_iff.2 fun g =>
        Subtype.ext (Subgroup.mem_centralizer_iff.1 z.2.2 g g.2)⟩
      invFun := fun z => ⟨z.1.1, z.1.2, Subgroup.mem_centralizer_iff.2 fun g hg =>
        congrArg Subtype.val (Subgroup.mem_center_iff.1 z.2 ⟨g, hg⟩)⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }

theorem card_inf_centralizer_of_mulEquiv {G Y : Type*} [Group G] [Group Y] {X : Subgroup G}
    (ψ : ↥X ≃* Y) {x : G} (hx : x ∈ X) :
    Nat.card ↥(X ⊓ Subgroup.centralizer ({x} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({ψ ⟨x, hx⟩} : Set Y)) := by
  have h1 : Nat.card ↥(X ⊓ Subgroup.centralizer ({x} : Set G)) =
      Nat.card ↥((X ⊓ Subgroup.centralizer ({x} : Set G)).subgroupOf X) :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
  rw [h1]
  refine Nat.card_congr (ψ.toEquiv.subtypeEquiv fun a => ?_)
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  simp only [a.2, true_and]
  constructor
  · intro h
    have h' : (a : ↥X) * ⟨x, hx⟩ = ⟨x, hx⟩ * a := Subtype.ext h
    show ψ a * ψ ⟨x, hx⟩ = ψ ⟨x, hx⟩ * ψ a
    rw [← map_mul, ← map_mul, h']
  · intro h
    have h' : ψ ((a : ↥X) * ⟨x, hx⟩) = ψ (⟨x, hx⟩ * a) := by
      rw [map_mul, map_mul]; exact h
    exact congrArg Subtype.val (ψ.injective h')

theorem card_isConj_mul_card_centralizer {G : Type*} [Group G] [Finite G] (t : G) :
    Nat.card {s : G // IsConj t s} * Nat.card (Subgroup.centralizer {t}) = Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) t
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  have e : Nat.card {s : G // IsConj t s} = Nat.card (MulAction.orbit (ConjAct G) t) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun s => by
      rw [ConjAct.mem_orbit_conjAct, isConj_comm])
  rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := MulAction.stabilizer (ConjAct G) t),
    Nat.card_eq_fintype_card (α := G), ← ConjAct.card]
  exact h

open Subgroup in
set_option linter.unusedSectionVars false in
theorem card_le_card_mul_of_conj {G : Type*} [Group G] [Finite G] (K : Subgroup G) (x : G)
    (X : Set G) (hX : ∀ k ∈ K, k * x * k⁻¹ ∈ X) :
    Nat.card K ≤ Nat.card X * Nat.card ↥(K ⊓ centralizer ({x} : Set G)) := by
  classical
  let rep : G → G := fun y => if h : ∃ k ∈ K, k * x * k⁻¹ = y then h.choose else 1
  have hrep : ∀ k ∈ K, rep (k * x * k⁻¹) ∈ K ∧
      rep (k * x * k⁻¹) * x * (rep (k * x * k⁻¹))⁻¹ = k * x * k⁻¹ := by
    intro k hk
    have h : ∃ k' ∈ K, k' * x * k'⁻¹ = k * x * k⁻¹ := ⟨k, hk, rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  have hmem : ∀ k : K, (rep ((k : G) * x * (k : G)⁻¹))⁻¹ * k ∈ K ⊓ centralizer ({x} : Set G) := by
    intro k
    obtain ⟨h1, h2⟩ := hrep k k.2
    refine mem_inf.mpr ⟨mul_mem (inv_mem h1) k.2, mem_centralizer_singleton_iff.mpr ?_⟩
    calc (rep ((k : G) * x * (k : G)⁻¹))⁻¹ * k * x =
        (rep ((k : G) * x * (k : G)⁻¹))⁻¹ * ((k : G) * x * (k : G)⁻¹) * k := by group
      _ = (rep ((k : G) * x * (k : G)⁻¹))⁻¹ * (rep ((k : G) * x * (k : G)⁻¹) * x *
          (rep ((k : G) * x * (k : G)⁻¹))⁻¹) * k := by rw [h2]
      _ = x * ((rep ((k : G) * x * (k : G)⁻¹))⁻¹ * k) := by group
  let F : K → X × ↥(K ⊓ centralizer ({x} : Set G)) := fun k =>
    (⟨(k : G) * x * (k : G)⁻¹, hX k k.2⟩, ⟨_, hmem k⟩)
  have hF : Function.Injective F := by
    intro k k' hkk'
    have h1 : (k : G) * x * (k : G)⁻¹ = k' * x * (k' : G)⁻¹ :=
      congrArg (fun p => (p.1 : G)) hkk'
    have h2 : (rep ((k : G) * x * (k : G)⁻¹))⁻¹ * k =
        (rep ((k' : G) * x * (k' : G)⁻¹))⁻¹ * k' := congrArg (fun p => (p.2 : G)) hkk'
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective F hF

theorem card_le_mul_card_centralizer {G : Type*} [Group G] [Finite G] (H : Subgroup G) (u : G)
    (S : Finset G) (hS : ∀ h ∈ H, h * u * h⁻¹ ∈ S) :
    Nat.card H ≤ S.card * Nat.card ↥(H ⊓ Subgroup.centralizer ({u} : Set G)) := by
  classical
  set C : Subgroup ↥H := (H ⊓ Subgroup.centralizer ({u} : Set G)).subgroupOf H with hC
  have h1 : Nat.card ↥H = Nat.card (↥H ⧸ C) * Nat.card C :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup C
  have h2 : Nat.card C = Nat.card ↥(H ⊓ Subgroup.centralizer ({u} : Set G)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hrel : ∀ a b : ↥H, (a : G) * u * (a : G)⁻¹ = (b : G) * u * (b : G)⁻¹ ↔ a⁻¹ * b ∈ C := by
    intro a b
    rw [hC, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      refine ⟨(a⁻¹ * b).2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      show (a : G)⁻¹ * b * u = u * ((a : G)⁻¹ * b)
      calc (a : G)⁻¹ * b * u = (a : G)⁻¹ * ((b : G) * u * (b : G)⁻¹) * b := by group
        _ = (a : G)⁻¹ * ((a : G) * u * (a : G)⁻¹) * b := by rw [← h]
        _ = u * ((a : G)⁻¹ * b) := by group
    · rintro ⟨-, h⟩
      have h' : (a : G)⁻¹ * b * u = u * ((a : G)⁻¹ * b) :=
        Subgroup.mem_centralizer_singleton_iff.mp h
      calc (a : G) * u * (a : G)⁻¹ = (a : G) * (u * ((a : G)⁻¹ * b)) * (b : G)⁻¹ := by group
        _ = (a : G) * ((a : G)⁻¹ * b * u) * (b : G)⁻¹ := by rw [h']
        _ = (b : G) * u * (b : G)⁻¹ := by group
  let f : ↥H ⧸ C → ↥S := Quotient.lift
    (fun h : ↥H => (⟨(h : G) * u * (h : G)⁻¹, hS h h.2⟩ : ↥S))
    (fun a b hab => Subtype.ext ((hrel a b).mpr (QuotientGroup.leftRel_apply.mp hab)))
  have hf : Function.Injective f := by
    intro q q'
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b =>
        intro h
        exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hrel a b).mp
          (congrArg Subtype.val h)))
  have h3 : Nat.card (↥H ⧸ C) ≤ S.card := by
    calc Nat.card (↥H ⧸ C) ≤ Nat.card ↥S := Nat.card_le_card_of_injective f hf
      _ = S.card := by simp
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ h3

theorem card_map_mk_eq {X : Type} [Group X] {N H : Subgroup X} [N.Normal]
    (h : H ⊓ N = ⊥) : Nat.card (H.map (QuotientGroup.mk' N)) = Nat.card H := by
  classical
  let f : H → H.map (QuotientGroup.mk' N) := fun x =>
    ⟨QuotientGroup.mk' N (x : X), ⟨x, x.2, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hxy' : (f x : X ⧸ N) = (f y : X ⧸ N) := congrArg Subtype.val hxy
    have hq : (QuotientGroup.mk (x : X) : X ⧸ N) = QuotientGroup.mk (y : X) := hxy'
    have hmemN : x.1 / y.1 ∈ N := (QuotientGroup.eq_iff_div_mem).mp hq
    have hmemH : x.1 / y.1 ∈ H := H.div_mem x.2 y.2
    have hbot : x.1 / y.1 ∈ (⊥ : Subgroup X) := by
      rw [← h]
      exact ⟨hmemH, hmemN⟩
    exact Subtype.ext (div_eq_one.mp (Subgroup.mem_bot.mp hbot))
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let e : H ≃ H.map (QuotientGroup.mk' N) := Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact Nat.card_congr e.symm

theorem card_quot_center_congr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (A ⧸ Subgroup.center A) = Nat.card (B ⧸ Subgroup.center B) := by
  have hmap : (Subgroup.center A).map e.toMonoidHom = Subgroup.center B := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine Subgroup.mem_center_iff.mpr fun b => ?_
      obtain ⟨b', rfl⟩ := e.surjective b
      have := congrArg e (Subgroup.mem_center_iff.mp ha b')
      simpa [map_mul] using this
    · intro hz
      refine ⟨e.symm z, Subgroup.mem_center_iff.mpr fun a => ?_, by simp⟩
      apply e.injective
      have := Subgroup.mem_center_iff.mp hz (e a)
      simpa [map_mul] using this
  exact Nat.card_congr
    (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hmap).toEquiv

theorem card_quot_center_of_bot {X : Type*} [Group X] (h : Subgroup.center X = ⊥) :
    Nat.card (X ⧸ Subgroup.center X) = Nat.card X := by
  rw [← Subgroup.index_eq_card, h, Subgroup.index_bot]

theorem card_quotient_center_congr {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) :
    Nat.card (P ⧸ Subgroup.center P) = Nat.card (Q ⧸ Subgroup.center Q) :=
  Nat.card_congr (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)).toEquiv

open Subgroup in
theorem card_quotient_center_map_centralizer {S : Type*} [Group S] {t : S}
    (B : Subgroup ↥(centralizer ({t} : Set S))) :
    Nat.card (↥(B.map (centralizer ({t} : Set S)).subtype) ⧸
      center ↥(B.map (centralizer ({t} : Set S)).subtype)) = Nat.card (↥B ⧸ center ↥B) :=
  (Nat.card_congr (QuotientGroup.congr _ _
    (B.equivMapOfInjective _ (centralizer ({t} : Set S)).subtype_injective)
    (Subgroup.map_center_eq _)).toEquiv).symm

theorem card_quotient_center_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (K : Subgroup A) :
    Nat.card (↥K ⧸ Subgroup.center ↥K) =
      Nat.card (↥(K.map (e : A →* B)) ⧸ Subgroup.center ↥(K.map (e : A →* B))) := by
  have hc := Subgroup.map_center_eq (MulEquiv.subgroupMap e K)
  exact Nat.card_congr (QuotientGroup.congr _ _ (MulEquiv.subgroupMap e K) hc).toEquiv

theorem card_quotient_center_of_eq_bot {X : Type} [Group X] (h : Subgroup.center X = ⊥) :
    Nat.card (X ⧸ Subgroup.center X) = Nat.card X :=
  Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).toEquiv

open Subgroup in
theorem card_range_conj {M : Type} [Group M] [Finite M] :
    Nat.card (MulAut.conj : M →* MulAut M).range = Nat.card (M ⧸ center M) := by
  have hker : (MulAut.conj : M →* MulAut M).ker = center M := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h y
      have := congrArg (fun φ : MulAut M => φ y) h
      simp only [MulAut.conj_apply, MulAut.one_apply] at this
      exact (mul_inv_eq_iff_eq_mul.mp this).symm
    · intro h
      ext y
      simp only [MulAut.conj_apply, MulAut.one_apply]
      rw [← h y]; group
  have e := (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj : M →* MulAut M))
  exact (Nat.card_congr e.toEquiv).symm

theorem card_sup_centralProd {Y : Type*} [Group Y] [Finite Y] {A B : Subgroup Y}
    (hAB : A ≤ Subgroup.centralizer (B : Set Y)) (hdisj : A ⊓ B = ⊥) :
    Nat.card (A ⊔ B : Subgroup Y) = Nat.card A * Nat.card B := by
  have comm : ∀ (a : A) (b : B), Commute (A.subtype a) (B.subtype b) := fun a b =>
    (Subgroup.mem_centralizer_iff.mp (hAB a.2) b b.2).symm
  have hinj : Function.Injective (MonoidHom.noncommCoprod A.subtype B.subtype comm) :=
    (MonoidHom.noncommCoprod_injective _ _ comm).mpr ⟨A.subtype_injective, B.subtype_injective,
      by rw [Subgroup.range_subtype, Subgroup.range_subtype, disjoint_iff]; exact hdisj⟩
  have hrange : (MonoidHom.noncommCoprod A.subtype B.subtype comm).range = A ⊔ B := by
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod]

open Subgroup in
theorem card_sup_zpowers_ge {W : Type*} [Group W] [Finite W] {N : Subgroup W} {u : W}
    (hu : u ∉ N) : 2 * Nat.card N ≤ Nat.card ↥(N ⊔ zpowers u) := by
  have hlt : Nat.card N < Nat.card ↥(N ⊔ zpowers u) :=
    card_lt_of_lt (lt_of_le_of_ne le_sup_left fun h => hu (h ▸ mem_sup_right (mem_zpowers u)))
  obtain ⟨c, hc⟩ := card_dvd_of_le (le_sup_left (b := zpowers u))
  have hpos : 0 < Nat.card N := Nat.card_pos
  rw [hc] at hlt ⊢
  have : 2 ≤ c := by
    by_contra hc2
    interval_cases c <;> omega
  nlinarith

theorem card_zpowers_le_three {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1) :
    Nat.card (Subgroup.zpowers g) ≤ 3 := by
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hg)

open Subgroup in
set_option linter.unusedSectionVars false in
theorem card_zpowers_le_two {X : Type*} [Group X] {a : X} (h : a * a = 1) :
    Nat.card (zpowers a) ≤ 2 := by
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h))

open Subgroup in
theorem card_zpowers_of_pow_eq {G : Type} [Group G] {x : G} (hx : x ^ 5 = 1) (hx1 : x ≠ 1) :
    Nat.card (zpowers x) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [Nat.card_zpowers, orderOf_eq_prime hx hx1]

open scoped commutatorElement in
theorem commutator_le_of_card_two_mul {G : Type*} [Group G] [Finite G] {A Y : Subgroup G}
    (hAY : A ≤ Y) (hc : Nat.card Y = 2 * Nat.card A) : ⁅Y, Y⁆ ≤ A := by
  have hi : (A.subgroupOf Y).index = 2 := by
    have h1 := Subgroup.card_mul_index (A.subgroupOf Y)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAY).toEquiv, hc] at h1
    have hA : 0 < Nat.card A := Nat.card_pos
    nlinarith
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have key : ⁅(⟨a, ha⟩ : Y), ⟨b, hb⟩⁆ ∈ A.subgroupOf Y := by
    rw [commutatorElement_def, mul_assoc, Subgroup.mul_mem_iff_of_index_two hi,
      Subgroup.mul_mem_iff_of_index_two hi, Subgroup.mul_mem_iff_of_index_two hi,
      Subgroup.inv_mem_iff, Subgroup.inv_mem_iff]
  exact Subgroup.mem_subgroupOf.1 key

theorem eq_zpowers_of_card_five {X : Type} [Group X] {U₀ : Subgroup X} (hc : Nat.card U₀ = 5) {u : X}
    (hu : u ∈ U₀) (hu1 : u ≠ 1) : U₀ = Subgroup.zpowers u := by
  have hle : Subgroup.zpowers u ≤ U₀ := Subgroup.zpowers_le.mpr hu
  have h1 : orderOf u ∣ 5 := by
    have := orderOf_dvd_natCard (⟨u, hu⟩ : U₀)
    rwa [Subgroup.orderOf_mk, hc] at this
  have h2 : orderOf u = 5 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h1 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hu1
    · exact h
  have : Finite U₀ := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Nat.card_zpowers, h2, hc]

theorem eq_zpowers_of_card_three {Y : Type*} [Group Y] {Z : Subgroup Y}
    (hZ : Nat.card Z = 3) {z : Y} (hz : z ∈ Z) (hz1 : z ≠ 1) : Z = Subgroup.zpowers z := by
  have : Finite Z := Nat.finite_of_card_ne_zero (by rw [hZ]; norm_num)
  have hz3 : orderOf z = 3 := by
    have h1 : orderOf z ∣ 3 := by
      rw [← hZ]
      have := orderOf_dvd_natCard (⟨z, hz⟩ : ↥Z)
      rwa [← Subgroup.orderOf_coe] at this
    rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hz1
    · exact h
  have hle : Subgroup.zpowers z ≤ Z := (Subgroup.zpowers_le).2 hz
  have hcard : Nat.card (Subgroup.zpowers z) = 3 := by rw [Nat.card_zpowers, hz3]
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hZ, hcard])).symm

open scoped commutatorElement in
open Subgroup in
theorem eq_zpowers_of_card_two {X : Type} [Group X] {S : Subgroup X} (hS : Nat.card S = 2)
    {a : X} (ha : a ∈ S) (ha1 : a ≠ 1) : S = zpowers a := by
  have : Finite S := Nat.finite_of_card_ne_zero (by rw [hS]; norm_num)
  have hle : zpowers a ≤ S := (zpowers_le).mpr ha
  have hdvd : orderOf a ∣ 2 := hS ▸ Subgroup.orderOf_dvd_natCard S ha
  have hne : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
  have ho : orderOf a = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact absurd h hne
    · exact h
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hS, Nat.card_zpowers, ho])).symm

theorem exists_central_ne_one {X : Type} [Group X] (h : Nat.card (Subgroup.center X) = 3) :
    ∃ c ∈ Subgroup.center X, c ≠ 1 := by
  by_contra hne
  have hbot : Subgroup.center X = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun c hc => by
    by_contra hc1
    exact hne ⟨c, hc, hc1⟩
  rw [hbot, Subgroup.card_bot] at h
  exact absurd h (by norm_num)

theorem exists_generator_three {M : Type*} [Group M] {Ys : Subgroup M} (hc : Nat.card Ys = 3) :
    ∃ x : M, x ∈ Ys ∧ x ^ 3 = 1 ∧ x ≠ 1 ∧ Ys = Subgroup.zpowers x := by
  have hfin : Finite Ys := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial Ys := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨x₁, hx₁⟩ := exists_ne (1 : Ys)
  have hx1 : (x₁ : M) ≠ 1 := fun h => hx₁ (Subtype.ext h)
  have hdvd : orderOf (x₁ : M) ∣ 3 := hc ▸ Subgroup.orderOf_dvd_natCard Ys x₁.2
  have hord : orderOf (x₁ : M) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1 hdvd).resolve_left (fun h => hx1 (orderOf_eq_one_iff.1 h))
  refine ⟨x₁, x₁.2, by simpa [hord] using pow_orderOf_eq_one (x₁ : M), hx1, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x₁.2)
  rw [Nat.card_zpowers, hord, hc]

theorem exists_mem_not_mem_zpowers {H : Type*} [Group H] [Finite H] {E : Subgroup H}
    (hE9 : Nat.card E = 9) (t : H) (ht3 : t ^ 3 = 1) : ∃ f ∈ E, f ∉ Subgroup.zpowers t := by
  by_contra hc
  push Not at hc
  have h1 := Subgroup.card_le_of_le (show E ≤ Subgroup.zpowers t from hc)
  rw [hE9, Nat.card_zpowers] at h1
  have h2 : orderOf t ≤ 3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one ht3)
  omega

theorem fd_card_isConj_mul_card_centralizer {G : Type*} [Group G] [Finite G] (p : G) :
    Nat.card {x | IsConj p x} * Nat.card (Subgroup.centralizer {p}) = Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) p
  have e1 : Nat.card (MulAction.orbit (ConjAct G) p) = Nat.card {x | IsConj p x} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [ConjAct.mem_orbit_conjAct, isConj_comm]
    exact Iff.rfl
  have e2 : Nat.card (MulAction.stabilizer (ConjAct G) p) =
      Nat.card (Subgroup.centralizer {p}) := by
    refine Nat.card_congr (Equiv.subtypeEquiv ConjAct.toConjAct.symm.toEquiv fun a => ?_)
    show a ∈ MulAction.stabilizer (ConjAct G) p ↔ ConjAct.ofConjAct a ∈ Subgroup.centralizer {p}
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, mul_inv_eq_iff_eq_mul,
      Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  have e3 : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.toConjAct.toEquiv.symm
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  rw [e1, e2, e3] at h
  exact h

theorem fi_card_centralizer_of_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    Nat.card ↥(Subgroup.centralizer ({b} : Set G)) = Nat.card ↥(Subgroup.centralizer ({a} : Set G)) := by
  obtain ⟨u, hu⟩ := isConj_iff.1 h
  have e : (Subgroup.centralizer ({b} : Set G) : Subgroup G) =
      (Subgroup.centralizer ({a} : Set G)).map (MulAut.conj u).toMonoidHom := by
    ext g
    simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    rw [← hu]
    constructor
    · intro hg
      refine ⟨u⁻¹ * g * u, ?_, by group⟩
      calc u⁻¹ * g * u * a = u⁻¹ * (g * (u * a * u⁻¹)) * u := by group
        _ = u⁻¹ * ((u * a * u⁻¹) * g) * u := by rw [hg]
        _ = a * (u⁻¹ * g * u) := by group
    · rintro ⟨y, hy, rfl⟩
      calc u * y * u⁻¹ * (u * a * u⁻¹) = u * (y * a) * u⁻¹ := by group
        _ = u * (a * y) * u⁻¹ := by rw [hy]
        _ = u * a * u⁻¹ * (u * y * u⁻¹) := by group
  rw [e, Subgroup.card_map_of_injective (MulAut.conj u).injective]

theorem fstd_cq_dvd_card {S : Type} [Group S] [Finite S] (I : Subgroup S) :
    Nat.card (↥I ⧸ Subgroup.center ↥I) ∣ Nat.card S :=
  (Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_subgroup_dvd_card I)

theorem le_center_of_card_two {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    (h2 : Nat.card N = 2) : N ≤ Subgroup.center G := by
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hn1 : n = 1
  · rw [hn1, mul_one, one_mul]
  have hc : g * n * g⁻¹ ∈ N := hN.conj_mem n hn g
  have hc1 : g * n * g⁻¹ ≠ 1 := by
    intro h
    apply hn1
    calc n = g⁻¹ * (g * n * g⁻¹) * g := by group
      _ = 1 := by rw [h]; group
  have hcn : g * n * g⁻¹ = n := by
    by_contra hne
    have h3 : 3 ≤ Nat.card N := by
      have hfin : Finite N := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
      have := Fintype.ofFinite N
      classical
      have hsub : ({1, ⟨n, hn⟩, ⟨_, hc⟩} : Finset N).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h
          exact hne (congrArg Subtype.val h).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hn1 (congrArg Subtype.val h).symm,
            fun h => hc1 (congrArg Subtype.val h).symm⟩
      rw [Nat.card_eq_fintype_card, ← hsub]
      exact Finset.card_le_univ _
    omega
  calc g * n = g * n * g⁻¹ * g := by group
    _ = n * g := by rw [hcn]

theorem le_center_of_normal_of_card_three {X : Type*} [Group X] (hperf : commutator X = ⊤)
    (W : Subgroup X) [W.Normal] (hW : Nat.card W = 3) : W ≤ Subgroup.center X := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic W := isCyclic_of_prime_card hW
  have hcomm : ∀ f g : MulAut W, f * g = g * f := fun f g =>
    (IsCyclic.mulAutMulEquiv W).injective (by simp only [map_mul, mul_comm])
  let φ : X →* MulAut W := MulAut.conjNormal
  have hker : commutator X ≤ φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm _ _
  intro w hw
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ φ.ker := hker (by rw [hperf]; exact Subgroup.mem_top g)
  rw [MonoidHom.mem_ker] at hg
  have h1 : g * w * g⁻¹ = w := by
    have := congrArg (fun f : MulAut W => ((f ⟨w, hw⟩ : W) : X)) hg
    simpa [φ, MulAut.conjNormal_apply] using this
  calc g * w = g * w * g⁻¹ * g := by group
    _ = w * g := by rw [h1]

theorem le_centralizer_of_perfect {G : Type} [Group G] [Finite G]
    {X Z : Subgroup G} (hX : ⁅X, X⁆ = X) (hXZ : X ≤ Subgroup.normalizer (Z : Set G))
    (hZ : Nat.card Z ≤ 4) : X ≤ Subgroup.centralizer (Z : Set G) := by
  classical
  set N := Subgroup.normalizer (Z : Set G) with hNdef
  let ρ : N →* Equiv.Perm Z := (MulAut.toPerm Z).comp Z.normalizerMonoidHom
  set X' : Subgroup N := X.subgroupOf N with hX'def
  have hX'map : X'.map N.subtype = X := by
    rw [hX'def, Subgroup.subgroupOf_map_subtype]
    exact inf_eq_left.2 hXZ
  have hX' : ⁅X', X'⁆ = X' := by
    apply Subgroup.map_injective N.subtype_injective
    rw [Subgroup.map_commutator, hX'map, hX]
  set H := X'.map ρ with hHdef
  have hH : ⁅H, H⁆ = H := by rw [hHdef, ← Subgroup.map_commutator, hX']
  obtain ⟨n, hn⟩ := (Equiv.Perm.isSolvable (α := Z) hZ).solvable
  have hle : ∀ k, H ≤ Subgroup.derivedSeries (Equiv.Perm Z) k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, ← hH]
      exact Subgroup.commutator_mono ih ih
  have hbot : H = ⊥ := eq_bot_iff.2 (hn ▸ hle n)
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  have hρ : ρ ⟨x, hXZ hx⟩ = 1 := by
    have h : ρ ⟨x, hXZ hx⟩ ∈ H := ⟨⟨x, hXZ hx⟩, hx, rfl⟩
    rw [hbot] at h
    exact h
  have h1 : ρ ⟨x, hXZ hx⟩ ⟨z, hz⟩ = ⟨z, hz⟩ := by rw [hρ]; rfl
  have h2 : x * z * x⁻¹ = z := by
    have h3 : ((Z.normalizerMonoidHom ⟨x, hXZ hx⟩ ⟨z, hz⟩ : Z) : G) = z := congrArg Subtype.val h1
    rwa [Subgroup.normalizerMonoidHom_apply_apply_coe] at h3
  calc z * x = x * z * x⁻¹ * x := by rw [h2]
    _ = x * z := by group

theorem le_centralizer_of_perfect_of_card_le_four {G : Type} [Group G] [Finite G]
    {V K : Subgroup G} (hV : Nat.card ↥V ≤ 4) (hKN : K ≤ Subgroup.normalizer (V : Set G))
    (hK : ⁅K, K⁆ = K) : K ≤ Subgroup.centralizer (V : Set G) := by
  classical
  have hperf : Group.IsPerfect ↥K := Subgroup.isPerfect_iff.mpr hK
  let φ : ↥K →* MulAut ↥V := V.normalizerMonoidHom.comp (Subgroup.inclusion hKN)
  have hsolv : Group.IsSolvable (MulAut ↥V) := by
    have h1 : Group.IsSolvable (Equiv.Perm ↥V) := Equiv.Perm.isSolvable hV
    exact Group.isSolvable_of_isSolvable_injective (f := MulAut.toPerm ↥V)
      (fun a b h => MulEquiv.ext fun x => congrArg (fun p => p x) h)
  have h2 : Group.IsPerfect ↥φ.range := Group.IsPerfect.range φ
  have h3 : Group.IsSolvable ↥φ.range := inferInstance
  have h4 : ∀ k : ↥K, φ k = 1 := by
    intro k
    obtain ⟨m, hm⟩ := h3.solvable
    have h5 := Group.IsPerfect.derivedSeries_eq_top ↥φ.range m
    rw [hm] at h5
    have h6 : (⟨φ k, ⟨k, rfl⟩⟩ : ↥φ.range) ∈ (⊤ : Subgroup ↥φ.range) := Subgroup.mem_top _
    rw [← h5, Subgroup.mem_bot] at h6
    exact congrArg Subtype.val h6
  intro k hk
  have h5 : (⟨k, hKN hk⟩ : ↥(Subgroup.normalizer (V : Set G))) ∈ V.normalizerMonoidHom.ker :=
    MonoidHom.mem_ker.mpr (h4 ⟨k, hk⟩)
  rw [Subgroup.normalizerMonoidHom_ker] at h5
  exact Subgroup.mem_subgroupOf.mp h5

open Subgroup in
theorem le_of_abelian_card_ge {G : Type*} [Group G] [Finite G] {T A : Subgroup G}
    (hAT : A ≤ T) (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcardT : Nat.card ↥T = 729) (hcardA : Nat.card ↥A = 81)
    (hC : ∀ t ∈ T, t ∉ A → Nat.card ↥(A ⊓ centralizer ({t} : Set G)) ≤ 9)
    (hZ : Nat.card ↥(T ⊓ centralizer (T : Set G)) ≤ 3) {B : Subgroup G} (hBT : B ≤ T)
    (hBab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hB : 81 ≤ Nat.card ↥B) : B ≤ A := by
  by_contra hBA
  obtain ⟨b, hbB, hbA⟩ := not_le_iff_exists_mem_notMem.1 hBA
  have hDle : A ⊓ B ≤ A ⊓ centralizer ({b} : Set G) := by
    intro d hd
    exact mem_inf.2 ⟨(mem_inf.1 hd).1,
      mem_centralizer_singleton_iff.2 (hBab d (mem_inf.1 hd).2 b hbB)⟩
  have hD9 : Nat.card ↥(A ⊓ B) ≤ 9 := (card_le_of_le hDle).trans (hC b (hBT hbB) hbA)
  have hAC : A ≤ T ⊓ centralizer ((A ⊓ B : Subgroup G) : Set G) := fun a ha =>
    mem_inf.2 ⟨hAT ha, mem_centralizer_iff.2 fun d hd => hAab d (mem_inf.1 hd).1 a ha⟩
  have hBC : B ≤ T ⊓ centralizer ((A ⊓ B : Subgroup G) : Set G) := fun c hc =>
    mem_inf.2 ⟨hBT hc, mem_centralizer_iff.2 fun d hd => hBab d (mem_inf.1 hd).2 c hc⟩
  set C : Subgroup G := T ⊓ centralizer ((A ⊓ B : Subgroup G) : Set G) with hCdef
  have h2 := Subgroup.relIndex_mul_card (H := B) (K := C)
  rw [inf_of_le_left hBC] at h2
  have hCpos : 0 < Nat.card ↥C := Nat.card_pos
  have hne : B.relIndex C ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    omega
  have hle := Subgroup.relIndex_le_of_le_right hAC hne
  have h1 := Subgroup.relIndex_mul_card (H := B) (K := A)
  rw [inf_comm] at h1
  have hkey : Nat.card ↥A * Nat.card ↥B ≤ Nat.card ↥C * Nat.card ↥(A ⊓ B) := by
    calc Nat.card ↥A * Nat.card ↥B
        = (B.relIndex A * Nat.card ↥(A ⊓ B)) * Nat.card ↥B := by rw [h1]
      _ ≤ (B.relIndex C * Nat.card ↥(A ⊓ B)) * Nat.card ↥B := by gcongr
      _ = (B.relIndex C * Nat.card ↥B) * Nat.card ↥(A ⊓ B) := by ring
      _ = Nat.card ↥C * Nat.card ↥(A ⊓ B) := by rw [h2]
  have hC729 : Nat.card ↥C ≤ 729 := hcardT ▸ card_le_of_le (inf_le_left : C ≤ T)
  have h6561 : 6561 ≤ Nat.card ↥C * Nat.card ↥(A ⊓ B) := by
    calc 6561 = 81 * 81 := by norm_num
      _ ≤ Nat.card ↥A * Nat.card ↥B := by rw [hcardA]; exact Nat.mul_le_mul_left 81 hB
      _ ≤ _ := hkey
  have hCeq : Nat.card ↥C = 729 := by
    by_contra hne'
    have h728 : Nat.card ↥C ≤ 728 := by omega
    have := Nat.mul_le_mul h728 hD9
    omega
  have hDeq : Nat.card ↥(A ⊓ B) = 9 := by
    by_contra hne'
    have h8 : Nat.card ↥(A ⊓ B) ≤ 8 := by omega
    have := Nat.mul_le_mul hC729 h8
    omega
  have hCT : C = T :=
    Subgroup.eq_of_le_of_card_ge (inf_le_left : C ≤ T) (by rw [hCeq, hcardT])
  have hDZ : A ⊓ B ≤ T ⊓ centralizer (T : Set G) := by
    intro d hd
    refine mem_inf.2 ⟨hAT (mem_inf.1 hd).1, mem_centralizer_iff.2 fun t ht => ?_⟩
    have htC : t ∈ C := hCT ▸ ht
    exact (mem_centralizer_iff.1 (mem_inf.1 htC).2 d hd).symm
  have := card_le_of_le hDZ
  omega

theorem lemmaQ_card_map {A : Type} [Group A] (N F : Subgroup A) [N.Normal]
    (h : F ⊓ N = ⊥) : Nat.card (F.map (QuotientGroup.mk' N)) = Nat.card F := by
  rw [← Subgroup.relIndex_ker (f := (QuotientGroup.mk' N : A →* A ⧸ N)) (K := F),
    QuotientGroup.ker_mk' N]
  have hdisj : Disjoint N F := disjoint_iff.mpr (by rw [inf_comm]; exact h)
  show (N.subgroupOf F).index = Nat.card F
  rw [Subgroup.subgroupOf_eq_bot.mpr hdisj, Subgroup.index_bot]

open Subgroup in
theorem mem_center_of_mem_ker {E S : Type*} [Group E] [Group S] (π : E →* S)
    (hk : Nat.card π.ker = 2) {z : E} (hz : z ∈ π.ker) : z ∈ center E := by
  classical
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hz1 : z = 1
  · rw [hz1]
    simp
  have hfin : (π.ker : Set E).Finite := by
    have : Finite π.ker := Nat.finite_of_card_ne_zero (by rw [hk]; norm_num)
    exact Set.toFinite _
  have hncard : (π.ker : Set E).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hk
  have h2 : ∀ w ∈ π.ker, w = 1 ∨ w = z := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have h3 : ({1, z, w} : Set E).ncard = 3 := by
      rw [Set.ncard_eq_three]
      exact ⟨1, z, w, fun h => hz1 h.symm, fun h => hcon.1 h.symm, fun h => hcon.2 h.symm, rfl⟩
    have hle : ({1, z, w} : Set E).ncard ≤ (π.ker : Set E).ncard := by
      refine Set.ncard_le_ncard ?_ hfin
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact π.ker.one_mem
      · exact hz
      · exact hw
    omega
  have hconj : g * z * g⁻¹ ∈ π.ker := π.normal_ker.conj_mem z hz g
  have hne : g * z * g⁻¹ ≠ 1 := by
    intro h1
    apply hz1
    calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
      _ = 1 := by rw [h1]; group
  rcases h2 _ hconj with h | h
  · exact absurd h hne
  · calc g * z = g * z * g⁻¹ * g := by group
      _ = z * g := by rw [h]

theorem natCard_center_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (Subgroup.center B) = Nat.card (Subgroup.center A) := by
  rw [← Subgroup.map_center_eq e, Subgroup.card_map_of_injective (f := (e : A →* B)) e.injective]

theorem natCard_centralizer_conj {G : Type*} [Group G] (g s : G) :
    Nat.card (Subgroup.centralizer ({g * s * g⁻¹} : Set G)) =
      Nat.card (Subgroup.centralizer ({s} : Set G)) := by
  have e : ∀ a : G, a ∈ Subgroup.centralizer ({s} : Set G) ↔
      (MulAut.conj g) a ∈ Subgroup.centralizer ({(MulAut.conj g) s} : Set G) := by
    intro a
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact (commute_map_iff (f := MulAut.conj g) (MulAut.conj g).injective).symm
  have := Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv e)
  simpa [MulAut.conj_apply] using this.symm

open Subgroup in
theorem natCard_centralizer_conj' {G : Type} [Group G] (g u : G) :
    Nat.card (centralizer ({g⁻¹ * u * g} : Set G)) = Nat.card (centralizer ({u} : Set G)) := by
  refine Nat.card_congr ⟨fun y => ⟨g * y * g⁻¹, ?_⟩, fun y => ⟨g⁻¹ * y * g, ?_⟩, fun y => ?_,
    fun y => ?_⟩
  · have hy := mem_centralizer_singleton_iff.1 y.2
    rw [mem_centralizer_singleton_iff]
    calc g * ↑y * g⁻¹ * u = g * (↑y * (g⁻¹ * u * g)) * g⁻¹ := by group
      _ = g * (g⁻¹ * u * g * ↑y) * g⁻¹ := by rw [hy]
      _ = u * (g * ↑y * g⁻¹) := by group
  · have hy := mem_centralizer_singleton_iff.1 y.2
    rw [mem_centralizer_singleton_iff]
    calc g⁻¹ * ↑y * g * (g⁻¹ * u * g) = g⁻¹ * (↑y * u) * g := by group
      _ = g⁻¹ * (u * ↑y) * g := by rw [hy]
      _ = g⁻¹ * u * g * (g⁻¹ * ↑y * g) := by group
  · exact Subtype.ext (by group)
  · exact Subtype.ext (by group)

open scoped commutatorElement in
open Subgroup in
theorem natCard_centralizer_subgroup {Y : Type} [Group Y] (X : Subgroup Y) (t : X) :
    Nat.card (centralizer ({t} : Set X)) = Nat.card ↥(X ⊓ centralizer ({(t : Y)} : Set Y)) := by
  have h : (centralizer ({t} : Set X)).map X.subtype = X ⊓ centralizer ({(t : Y)} : Set Y) := by
    ext y
    simp only [mem_map, mem_inf, mem_centralizer_singleton_iff, subtype_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, Submonoid.commute_coe_coe.mpr hx⟩
    · rintro ⟨hyX, hy⟩
      exact ⟨⟨y, hyX⟩, Submonoid.commute_coe_coe.mp hy, rfl⟩
  rw [← h, Subgroup.card_map_of_injective X.subtype_injective]

theorem natCard_commutator_dvd {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (commutator H) ∣ Nat.card (commutator G) := by
  have h1 : (commutator H).map H.subtype ≤ commutator G := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    have : (⊤ : Subgroup H).map H.subtype = H := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [this]
    exact Subgroup.commutator_mono le_top le_top
  have h2 := Subgroup.card_dvd_of_le h1
  rwa [Subgroup.card_map_of_injective H.subtype_injective] at h2

theorem nonempty_mulEquiv_centerQuot {Y : Type} [Group Y] (h : Nat.card (Subgroup.center Y) = 1) :
    Nonempty (Y ≃* Y ⧸ Subgroup.center Y) := by
  have hbot : Subgroup.center Y = ⊥ := Subgroup.eq_bot_of_card_eq _ h
  exact ⟨QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)⟩

theorem normal_card_two_le_center {X : Type} [Group X] {N : Subgroup X} [N.Normal]
    (hN : Nat.card N = 2) : N ≤ Subgroup.center X := by
  classical
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hz1 : z = 1
  · rw [hz1, mul_one, one_mul]
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : N)).mp hN
  have hzN : (⟨z, hz⟩ : N) = y := huniq _ (by simpa using hz1)
  have hconj : (⟨g * z * g⁻¹, (inferInstance : N.Normal).conj_mem z hz g⟩ : N) = y :=
    huniq _ (by
      intro h
      have h' : g * z * g⁻¹ = 1 := congrArg Subtype.val h
      have hz' : z = 1 := by
        have := congrArg (fun t => g⁻¹ * t * g) h'
        simpa [mul_assoc] using this
      exact hz1 hz')
  have hzz : g * z * g⁻¹ = z := congrArg Subtype.val (hconj.trans hzN.symm)
  calc g * z = (g * z * g⁻¹) * g := by group
    _ = z * g := by rw [hzz]

open scoped commutatorElement in
open Subgroup in
theorem odd_card_center_of_noInvol {G : Type} [Group G] [Finite G] {J : Subgroup G}
    (hnoc : ∀ c ∈ J, (∀ g ∈ J, c * g = g * c) → c * c = 1 → c = 1) :
    Odd (Nat.card ↥(center ↥J)) := by
  by_contra hne
  have heven : Even (Nat.card ↥(center ↥J)) := Nat.not_odd_iff_even.mp hne
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := ↥(center ↥J)) 2 heven.two_dvd
  set c' : ↥J := (c : ↥J) with hc'
  set g : G := (c' : G) with hg
  have hog : orderOf g = 2 := by
    rw [hg, Subgroup.orderOf_coe, hc', Subgroup.orderOf_coe, hc]
  have hg2 : g * g = 1 := by
    have := pow_orderOf_eq_one g
    rw [hog, pow_two] at this
    exact this
  have hgJ : g ∈ J := c'.2
  have hgc : ∀ x ∈ J, g * x = x * g := by
    intro x hx
    have := congrArg Subtype.val (Subgroup.mem_center_iff.mp c.2 ⟨x, hx⟩)
    simpa [hg, hc', Subgroup.coe_mul] using this.symm
  have := hnoc g hgJ hgc hg2
  rw [this, orderOf_one] at hog
  omega

theorem odd_card_commutator_of_comm {A : Type*} [Group A] (h : ∀ a b : A, a * b = b * a) :
    Odd (Nat.card (commutator A)) := by
  have : commutator A = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact h a b
  rw [this, Subgroup.card_bot]
  exact odd_one

theorem pow_three_of_mem_center {K : Type} [Group K] (hn : Nat.card (Subgroup.center K) = 3)
    {c : K} (hc : c ∈ Subgroup.center K) : c ^ 3 = 1 := by
  have h1 : (⟨c, hc⟩ : Subgroup.center K) ^ 3 = 1 := by
    have h2 := pow_card_eq_one' (G := Subgroup.center K) (x := ⟨c, hc⟩)
    rwa [hn] at h2
  simpa using congrArg Subtype.val h1

open Subgroup in
theorem ru_card_inf_centralizer_conj {M : Type*} [Group M] {P : Subgroup M} {g : M} (hg : g ∈ P)
    (x : M) : Nat.card ↥(P ⊓ centralizer ({g * x * g⁻¹} : Set M)) =
      Nat.card ↥(P ⊓ centralizer ({x} : Set M)) := by
  have e : (P ⊓ centralizer ({x} : Set M)).map (MulAut.conj g).toMonoidHom =
      P ⊓ centralizer ({g * x * g⁻¹} : Set M) := by
    ext y
    simp only [mem_map, mem_inf, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · rintro ⟨z, ⟨hzP, hz⟩, rfl⟩
      refine ⟨P.mul_mem (P.mul_mem hg hzP) (P.inv_mem hg), ?_⟩
      calc g * z * g⁻¹ * (g * x * g⁻¹) = g * (z * x) * g⁻¹ := by group
        _ = g * (x * z) * g⁻¹ := by rw [hz]
        _ = g * x * g⁻¹ * (g * z * g⁻¹) := by group
    · rintro ⟨hyP, hy⟩
      refine ⟨g⁻¹ * y * g, ⟨P.mul_mem (P.mul_mem (P.inv_mem hg) hyP) hg, ?_⟩, by group⟩
      calc g⁻¹ * y * g * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
        _ = g⁻¹ * (g * x * g⁻¹ * y) * g := by rw [hy]
        _ = x * (g⁻¹ * y * g) := by group
  rw [← e, Subgroup.card_map_of_injective (MulAut.conj g).injective]

theorem zpowers_eq_of_card_three {H : Type*} [Group H] [Finite H] {B : Subgroup H}
    (hB : Nat.card ↥B = 3) {b : H} (hb : b ∈ B) (hb1 : b ≠ 1) :
    Subgroup.zpowers b = B := by
  have hdvd : orderOf b ∣ 3 := by
    have h := orderOf_dvd_natCard (⟨b, hb⟩ : ↥B)
    rwa [hB, Subgroup.orderOf_mk] at h
  have hord : orderOf b = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd (orderOf b) hdvd with h1 | h3
    · exact absurd h1 (orderOf_eq_one_iff.not.mpr hb1)
    · exact h3
  have hcard : Nat.card (↥(Subgroup.zpowers b)) = 3 := by
    rw [Nat.card_zpowers, hord]
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb) (by rw [hcard, hB])

section

open Subgroup
variable {G : Type*} [Group G]

theorem card_cent_le (K : Subgroup G) [Finite K] {x : G} {m : ℕ}
    (hm : m ≤ Nat.card {y | ∃ k ∈ K, y = k⁻¹ * x * k}) :
    Nat.card ↥(K ⊓ centralizer {x}) * m ≤ Nat.card K := by
  set S := {y | ∃ k ∈ K, y = k⁻¹ * x * k}
  have hS : ∀ y : S, ∃ k : K, (y : G) = (k : G)⁻¹ * x * k := fun y => by
    obtain ⟨k, hk, e⟩ := y.2
    exact ⟨⟨k, hk⟩, e⟩
  choose kf hkf using hS
  let F : ↥(K ⊓ centralizer {x}) × S → K := fun cy =>
    ⟨cy.1 * kf cy.2, K.mul_mem (mem_inf.1 cy.1.2).1 (kf cy.2).2⟩
  have hF : Function.Injective F := by
    rintro ⟨c, y⟩ ⟨c', y'⟩ e
    have e' : (c : G) * kf y = c' * kf y' := congrArg Subtype.val e
    have hc : x * c = c * x := (mem_centralizer_singleton_iff.1 (mem_inf.1 c.2).2).symm
    have hc' : x * c' = c' * x := (mem_centralizer_singleton_iff.1 (mem_inf.1 c'.2).2).symm
    have conj : ∀ (d : G) (k : G), x * d = d * x → (d * k)⁻¹ * x * (d * k) = k⁻¹ * x * k := by
      intro d k hd
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc x, hd]
      group
    have hy : y = y' := by
      apply Subtype.ext
      calc (y : G) = (kf y : G)⁻¹ * x * kf y := hkf y
        _ = ((c : G) * kf y)⁻¹ * x * ((c : G) * kf y) := (conj c _ hc).symm
        _ = ((c' : G) * kf y')⁻¹ * x * ((c' : G) * kf y') := by rw [e']
        _ = (kf y' : G)⁻¹ * x * kf y' := conj c' _ hc'
        _ = y' := (hkf y').symm
    subst hy
    have : (c : G) = c' := mul_right_cancel e'
    rw [Subtype.ext this]
  have hfin : Finite (↥(K ⊓ centralizer {x}) × S) := Finite.of_injective F hF
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod] at this
  calc Nat.card ↥(K ⊓ centralizer {x}) * m ≤ Nat.card ↥(K ⊓ centralizer {x}) * Nat.card S :=
        Nat.mul_le_mul_left _ hm
    _ ≤ _ := this

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem eq_of_mk_eq_of_mul_self_eq_one (hodd : Odd (Nat.card (center G))) {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (hab : (a : G ⧸ center G) = (b : G ⧸ center G)) : a = b := by
  have hz : a⁻¹ * b ∈ center G := QuotientGroup.eq.mp hab
  set ζ := a⁻¹ * b with hζ
  have hbζ : b = a * ζ := by rw [hζ]; group
  have hcomm : a * ζ = ζ * a := Subgroup.mem_center_iff.mp hz a
  have hζ2 : ζ * ζ = 1 := by
    have : b * b = (a * a) * (ζ * ζ) := by
      rw [hbζ]
      calc a * ζ * (a * ζ) = a * (ζ * a) * ζ := by group
        _ = a * (a * ζ) * ζ := by rw [hcomm]
        _ = (a * a) * (ζ * ζ) := by group
    rwa [hb, ha, one_mul, eq_comm] at this
  have hord : orderOf (⟨ζ, hz⟩ : center G) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    simp [sq, hζ2]
  have hord2 : orderOf (⟨ζ, hz⟩ : center G) ∣ Nat.card (center G) := orderOf_dvd_natCard _
  have h1 : orderOf (⟨ζ, hz⟩ : center G) = 1 := by
    have hcop : Nat.Coprime 2 (Nat.card (center G)) := (Nat.coprime_two_left).mpr hodd
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hord hcop) hord2
  have hζ1 : ζ = 1 := by
    have := orderOf_eq_one_iff.mp h1
    exact congrArg Subtype.val this
  rw [hbζ, hζ1, mul_one]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem card_centralizer_image_conj (g : G) (S : Set G) :
    Nat.card (centralizer ((fun s => g * s * g⁻¹) '' S)) = Nat.card (centralizer S) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv fun x => ?_).symm
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro hx t ht
    obtain ⟨s, hs, rfl⟩ := ht
    have := hx s hs
    show g * s * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * s * g⁻¹)
    calc g * s * g⁻¹ * (g * x * g⁻¹) = g * (s * x) * g⁻¹ := by group
      _ = g * (x * s) * g⁻¹ := by rw [this]
      _ = g * x * g⁻¹ * (g * s * g⁻¹) := by group
  · intro h s hs
    have := h (g * s * g⁻¹) ⟨s, hs, rfl⟩
    change g * s * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * s * g⁻¹) at this
    have h2 : g * (s * x) * g⁻¹ = g * (x * s) * g⁻¹ := by
      calc g * (s * x) * g⁻¹ = g * s * g⁻¹ * (g * x * g⁻¹) := by group
        _ = g * x * g⁻¹ * (g * s * g⁻¹) := this
        _ = g * (x * s) * g⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel h2)

theorem card_inf_centralizer_conj_of_mem_normalizer {A : Subgroup G} {c : G}
    (hc : c ∈ normalizer (A : Set G)) (w : G) :
    Nat.card (A ⊓ centralizer ({c * w * c⁻¹} : Set G) : Subgroup G) =
      Nat.card (A ⊓ centralizer ({w} : Set G) : Subgroup G) := by
  have heq : (A ⊓ centralizer ({w} : Set G)).map (MulAut.conj c).toMonoidHom =
      A ⊓ centralizer ({c * w * c⁻¹} : Set G) := by
    ext b
    rw [mem_map_equiv, MulAut.conj_symm_apply, mem_inf, mem_inf,
      mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    have hA : c⁻¹ * b * c ∈ A ↔ b ∈ A := by
      rw [mem_normalizer_iff.mp hc (c⁻¹ * b * c)]
      rw [show c * (c⁻¹ * b * c) * c⁻¹ = b by group]
    rw [hA]
    refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · calc b * (c * w * c⁻¹) = c * (c⁻¹ * b * c * w) * c⁻¹ := by group
        _ = c * (w * (c⁻¹ * b * c)) * c⁻¹ := by rw [h1]
        _ = c * w * c⁻¹ * b := by group
    · calc c⁻¹ * b * c * w = c⁻¹ * (b * (c * w * c⁻¹)) * c := by group
        _ = c⁻¹ * (c * w * c⁻¹ * b) * c := by rw [h1]
        _ = w * (c⁻¹ * b * c) := by group
  rw [← heq, card_map_of_injective (MulAut.conj c).injective]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem card_inf_centralizer_conj' {U : Subgroup G} {g : G} (hg : g ∈ normalizer (U : Set G))
    (a : G) :
    Nat.card (U ⊓ centralizer ({g * a * g⁻¹} : Set G) : Subgroup G) =
      Nat.card (U ⊓ centralizer ({a} : Set G) : Subgroup G) := by
  have key : ∀ (g a : G), g ∈ normalizer (U : Set G) →
      Nat.card (U ⊓ centralizer ({a} : Set G) : Subgroup G) ≤
        Nat.card (U ⊓ centralizer ({g * a * g⁻¹} : Set G) : Subgroup G) := by
    intro g a hg
    rw [← Subgroup.card_map_of_injective (K := U ⊓ centralizer ({a} : Set G))
      (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective]
    apply Subgroup.card_le_of_le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxU, hxa⟩ := Subgroup.mem_inf.mp hx
    refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_normalizer_iff.mp hg x).mp hxU, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hxa ⊢
    change g * x * g⁻¹ * (g * a * g⁻¹) = g * a * g⁻¹ * (g * x * g⁻¹)
    calc g * x * g⁻¹ * (g * a * g⁻¹) = g * (x * a) * g⁻¹ := by group
      _ = g * (a * x) * g⁻¹ := by rw [hxa]
      _ = g * a * g⁻¹ * (g * x * g⁻¹) := by group
  refine le_antisymm ?_ (key g a hg)
  have := key g⁻¹ (g * a * g⁻¹) (inv_mem hg)
  rwa [show g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a by group] at this

theorem centralizes_of_card_three {D Q : Subgroup G} (hD : Nat.card D = 3) (hQ : Nat.card Q = 5)
    (hN : D ≤ normalizer (Q : Set G)) : D ≤ centralizer (Q : Set G) := by
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcyc : IsCyclic Q := isCyclic_of_prime_card (p := 5) hQ
  let ψ : D →* MulAut Q := Q.normalizerMonoidHom.comp (Subgroup.inclusion hN)
  have hAut : Nat.card (MulAut Q) = 4 := by
    rw [IsCyclic.card_mulAut, hQ]
    decide
  intro d hd q hq
  have h3 : orderOf (ψ ⟨d, hd⟩) ∣ 3 :=
    (orderOf_map_dvd ψ _).trans (hD ▸ orderOf_dvd_natCard _)
  have h4 : orderOf (ψ ⟨d, hd⟩) ∣ 4 := hAut ▸ orderOf_dvd_natCard _
  have h1 : orderOf (ψ ⟨d, hd⟩) = 1 := by
    have := Nat.dvd_gcd h3 h4
    simpa using this
  have hid : ψ ⟨d, hd⟩ = 1 := orderOf_eq_one_iff.mp h1
  have h := congrArg (fun a : MulAut Q => (a ⟨q, hq⟩ : G)) hid
  change ((Q.normalizerMonoidHom (Subgroup.inclusion hN ⟨d, hd⟩)) ⟨q, hq⟩ : G) = q at h
  rw [Subgroup.normalizerMonoidHom_apply_apply_coe] at h
  have h' : d * q * d⁻¹ = q := h
  calc q * d = d * q * d⁻¹ * d := by rw [h']
    _ = d * q := by group

omit [Finite G] in
theorem eq_one_of_central_of_sq {X : Subgroup G} (hZ : Odd (Nat.card (center X))) {y : G}
    (hy : y ∈ X) (hyc : ∀ a ∈ X, a * y = y * a) (hsq : y * y = 1) : y = 1 := by
  have hmem : (⟨y, hy⟩ : X) ∈ center X :=
    Subgroup.mem_center_iff.2 fun a => Subtype.ext (hyc a a.2)
  set z : center X := ⟨⟨y, hy⟩, hmem⟩ with hz
  have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one (by
    rw [sq]; exact Subtype.ext (Subtype.ext hsq))
  have hodd : Odd (orderOf z) := Odd.of_dvd_nat hZ (orderOf_dvd_natCard z)
  have h1 : orderOf z = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · exact h
    · rw [h] at hodd; exact absurd hodd (by decide)
  have hz1 : z = 1 := orderOf_eq_one_iff.1 h1
  have h4 : (z : X) = 1 := by rw [hz1]; rfl
  exact congrArg Subtype.val h4

omit [Finite G] in
theorem odd_center_map_equiv {X : Subgroup G} (φ : G ≃* G) (hZ : Odd (Nat.card (center X))) :
    Odd (Nat.card (center (X.map φ.toMonoidHom))) := by
  set e1 : X ≃* X.map φ.toMonoidHom := X.equivMapOfInjective φ.toMonoidHom φ.injective
  have hc : (center X).map (e1 : X →* X.map φ.toMonoidHom) =
      center (X.map φ.toMonoidHom) := Subgroup.map_center_eq e1
  rw [← hc, Subgroup.card_map_of_injective e1.injective]
  exact hZ

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem eq_one_of_mem_inf_centralizer (hZ : Odd (Nat.card (center L))) {a : G} (haL : a ∈ L)
    (haK : a ∈ centralizer (L : Set G)) (ha2 : a * a = 1) : a = 1 := by
  have hz : (⟨a, haL⟩ : L) ∈ center L := mem_center_iff.mpr fun l =>
    Subtype.ext (mem_centralizer_iff.mp haK l l.2)
  have hx2 : (⟨a, haL⟩ : L) ^ 2 = 1 := Subtype.ext (by simpa [pow_two] using ha2)
  have hodd : Odd (orderOf (⟨a, haL⟩ : L)) := hZ.of_dvd_nat (Subgroup.orderOf_dvd_natCard _ hz)
  have h1 : orderOf (⟨a, haL⟩ : L) ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
  have h2 : orderOf (⟨a, haL⟩ : L) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at hodd
      exact absurd hodd (by decide)
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp h2)

end

section

open Subgroup
variable {M : Type*} [Group M]

theorem card_inf_centralizer_conj_eq_sixS {Z : Subgroup M} {u : M} (hu : u ∈ normalizer (Z : Set M))
    (a : M) :
    Nat.card ↥(Z ⊓ centralizer ({u * a * u⁻¹} : Set M)) =
      Nat.card ↥(Z ⊓ centralizer ({a} : Set M)) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj u).toEquiv fun x => ?_)
  have key : ∀ x y : M, u * x * u⁻¹ * (u * y * u⁻¹) = u * (x * y) * u⁻¹ := fun x y => by group
  have hcomm : x * a = a * x ↔ u * x * u⁻¹ * (u * a * u⁻¹) = u * a * u⁻¹ * (u * x * u⁻¹) := by
    rw [key, key]
    constructor
    · intro h
      rw [h]
    · intro h
      have := congrArg (fun z => u⁻¹ * z * u) h
      simpa [mul_assoc] using this
  rw [mem_inf, mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, commute_iff_eq,
    commute_iff_eq, show (MulAut.conj u).toEquiv x = u * x * u⁻¹ from rfl, hcomm,
    mem_normalizer_iff.1 hu x]

end

section

open Subgroup
variable {P : Type*} [Group P]

theorem card_le_two_mul_card_centralizer [Finite P] {z : P} (hz : z * z = 1)
    {A : Subgroup P} (q : P) (hcomm : ∀ a ∈ A, a * q * a⁻¹ * q⁻¹ = 1 ∨ a * q * a⁻¹ * q⁻¹ = z)
    (hcentral : ∀ a ∈ A, a * z = z * a) :
    Nat.card A ≤ 2 * Nat.card ↥(A ⊓ Subgroup.centralizer ({q} : Set P)) := by
  classical
  by_cases hA : A ≤ Subgroup.centralizer ({q} : Set P)
  · rw [inf_eq_left.2 hA]; omega
  · obtain ⟨a₀, ha₀, ha₀C⟩ := Set.not_subset.mp hA
    have hmem : ∀ a ∈ A, a ∈ Subgroup.centralizer ({q} : Set P) ↔ a * q = q * a := by
      intro a _
      exact Subgroup.mem_centralizer_singleton_iff
    have hz0 : ∀ a ∈ A, a * q ≠ q * a → a * q = z * (q * a) := by
      intro a ha hne
      rcases hcomm a ha with h | h
      · exact absurd (by
          calc a * q = (a * q * a⁻¹ * q⁻¹) * (q * a) := by group
            _ = q * a := by rw [h, one_mul]) hne
      · calc a * q = (a * q * a⁻¹ * q⁻¹) * (q * a) := by group
          _ = z * (q * a) := by rw [h]
    have hsub : (A : Set P) ⊆ ↑(A ⊓ Subgroup.centralizer ({q} : Set P)) ∪
        (fun c => a₀ * c) '' ↑(A ⊓ Subgroup.centralizer ({q} : Set P)) := by
      intro a ha
      by_cases haC : a ∈ Subgroup.centralizer ({q} : Set P)
      · exact Or.inl ⟨ha, haC⟩
      · refine Or.inr ⟨a₀⁻¹ * a, ⟨A.mul_mem (A.inv_mem ha₀) ha, ?_⟩, by group⟩
        show a₀⁻¹ * a ∈ Subgroup.centralizer ({q} : Set P)
        rw [hmem _ (A.mul_mem (A.inv_mem ha₀) ha)]
        have hne : a * q ≠ q * a := fun h => haC ((hmem a ha).2 h)
        have hne₀ : a₀ * q ≠ q * a₀ := fun h => ha₀C ((hmem a₀ ha₀).2 h)
        have h1 := hz0 a ha hne
        have h2 := hz0 a₀ ha₀ hne₀
        have hza : a₀⁻¹ * z = z * a₀⁻¹ := hcentral _ (A.inv_mem ha₀)
        have hq0 : a₀⁻¹ * q = z * (q * a₀⁻¹) := by
          calc a₀⁻¹ * q = a₀⁻¹ * (q * a₀) * a₀⁻¹ := by group
            _ = a₀⁻¹ * (z * (a₀ * q)) * a₀⁻¹ := by
              rw [show q * a₀ = z * (a₀ * q) from by
                calc q * a₀ = z * (z * (q * a₀)) := by rw [← mul_assoc, hz, one_mul]
                  _ = z * (a₀ * q) := by rw [h2]]
            _ = z * (q * a₀⁻¹) := by
              calc a₀⁻¹ * (z * (a₀ * q)) * a₀⁻¹ = (a₀⁻¹ * z) * (a₀ * q) * a₀⁻¹ := by group
                _ = (z * a₀⁻¹) * (a₀ * q) * a₀⁻¹ := by rw [hza]
                _ = z * q * a₀⁻¹ := by group
                _ = z * (q * a₀⁻¹) := by group
        calc a₀⁻¹ * a * q = a₀⁻¹ * (a * q) := by group
          _ = a₀⁻¹ * (z * (q * a)) := by rw [h1]
          _ = (a₀⁻¹ * z) * (q * a) := by group
          _ = (z * a₀⁻¹) * (q * a) := by rw [hza]
          _ = z * ((a₀⁻¹ * q) * a) := by group
          _ = z * ((z * (q * a₀⁻¹)) * a) := by rw [hq0]
          _ = (z * z) * (q * (a₀⁻¹ * a)) := by group
          _ = q * (a₀⁻¹ * a) := by rw [hz, one_mul]
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (↑(A ⊓ Subgroup.centralizer ({q} : Set P)) : Set P)
      ((fun c => a₀ * c) '' ↑(A ⊓ Subgroup.centralizer ({q} : Set P)))
    rw [Set.ncard_image_of_injective _ (mul_right_injective a₀)] at h2
    have e1 : Nat.card ↥A = (A : Set P).ncard := Nat.card_coe_set_eq _
    have e2 : Nat.card ↥(A ⊓ Subgroup.centralizer ({q} : Set P)) =
        (↑(A ⊓ Subgroup.centralizer ({q} : Set P)) : Set P).ncard := Nat.card_coe_set_eq _
    omega

end

section

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem mem_of_mem_sup {M N : Subgroup Q} [N.Normal] (hodd : Odd (Nat.card N))
    (hNM : N ≤ centralizer (M : Set Q)) {x : Q} (hx : x ∈ M ⊔ N) {k : ℕ} (hk : x ^ 2 ^ k = 1) :
    x ∈ M := by
  obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup_of_normal_right.mp hx
  have hc : Commute m n := (mem_centralizer_iff.mp (hNM hn)) m hm
  have h1 : n ^ 2 ^ k = (m ^ 2 ^ k)⁻¹ := by
    rw [hc.mul_pow] at hk
    exact eq_inv_of_mul_eq_one_right hk
  have hcop : Nat.Coprime (2 ^ k) (orderOf n) := by
    refine Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => ?_)
    have : Odd (orderOf n) := by
      have h := Subgroup.orderOf_dvd_natCard N hn
      exact hodd.of_dvd_nat h
    exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr h2)
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime hcop
  have hnM : n ∈ M := by
    rw [← hj, h1]
    exact pow_mem (inv_mem (pow_mem hm _)) j
  exact mul_mem hm hnM

end

section

open Subgroup
variable {X : Type*} [Group X]

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem card_le_of_orbit {N : Subgroup X} {x : X} (I : Finset X)
    (hI : ∀ n ∈ N, n * x * n⁻¹ ∈ I) :
    Nat.card N ≤ I.card * Nat.card (N ⊓ centralizer ({x} : Set X) : Subgroup X) := by
  classical
  set D : Subgroup N := (N ⊓ centralizer ({x} : Set X)).subgroupOf N with hDdef
  have hD : Nat.card D = Nat.card (N ⊓ centralizer ({x} : Set X) : Subgroup X) :=
    Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  have hmemD : ∀ a b : N, a⁻¹ * b ∈ D ↔ (a : X) * x * (a : X)⁻¹ = (b : X) * x * (b : X)⁻¹ := by
    intro a b
    rw [hDdef, mem_subgroupOf, coe_mul, coe_inv, mem_inf, mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨-, hc⟩
      have e : (a : X)⁻¹ * b * x * ((a : X)⁻¹ * b)⁻¹ = x := by rw [hc, mul_inv_cancel_right]
      calc (a : X) * x * (a : X)⁻¹
          = a * ((a : X)⁻¹ * b * x * ((a : X)⁻¹ * b)⁻¹) * (a : X)⁻¹ := by rw [e]
        _ = (b : X) * x * (b : X)⁻¹ := by group
    · intro h
      refine ⟨mul_mem (inv_mem a.2) b.2, ?_⟩
      calc (a : X)⁻¹ * b * x = (a : X)⁻¹ * ((b : X) * x * (b : X)⁻¹) * b := by group
        _ = (a : X)⁻¹ * ((a : X) * x * (a : X)⁻¹) * b := by rw [h]
        _ = x * ((a : X)⁻¹ * b) := by group
  let f : N ⧸ D → I := Quotient.lift (fun n : N => ⟨(n : X) * x * (n : X)⁻¹, hI n n.2⟩)
    (fun a b hab => Subtype.ext ((hmemD a b).mp (QuotientGroup.leftRel_apply.mp hab)))
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on
    induction q₂ using QuotientGroup.induction_on
    rw [QuotientGroup.eq]
    exact (hmemD _ _).mpr (congrArg Subtype.val h)
  have h1 : Nat.card (N ⧸ D) ≤ I.card := by
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card (α := I), Fintype.card_coe] at this
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup D, hD]
  exact Nat.mul_le_mul_right _ h1

theorem exists_zpowers_of_card_two {S : Subgroup X} (hS : Nat.card S = 2) :
    ∃ a ∈ S, a ≠ 1 ∧ S = zpowers a := by
  rcases S.bot_or_exists_ne_one with h | ⟨a, haS, ha1⟩
  · rw [h, Subgroup.card_bot] at hS
    exact absurd hS (by norm_num)
  refine ⟨a, haS, ha1, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr haS) ?_).symm⟩
  rw [hS, Nat.card_zpowers]
  have hdvd : orderOf a ∣ 2 := hS ▸ Subgroup.orderOf_dvd_natCard S haS
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) ha1
  · exact h.ge

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X] {N : Subgroup X} [N.Normal]

omit [Finite X] in
theorem not_two_dvd_card_ker_mk'_of_odd (hN : Odd (Nat.card N)) :
    ¬ 2 ∣ Nat.card (QuotientGroup.mk' N).ker := by
  rw [QuotientGroup.ker_mk']
  intro h
  exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr h)

end

section

open Subgroup
variable {Y' : Type} [Group Y']

theorem zpowers_eq_of_card_eq_three {Z : Subgroup Y'} (hZ : Nat.card Z = 3) {z : Y'} (hz : z ∈ Z)
    (hz1 : z ≠ 1) : zpowers z = Z := by
  have hfin : Finite Z := Nat.finite_of_card_ne_zero (by rw [hZ]; norm_num)
  have hd : orderOf z ∣ 3 := hZ ▸ Subgroup.orderOf_dvd_natCard Z hz
  have hxo : orderOf z = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hz1
    · exact h
  refine eq_of_le_of_card_ge (zpowers_le.2 hz) ?_
  rw [Nat.card_zpowers, hxo, hZ]

end

section

open Subgroup
variable {α : Type} [Group α] [DecidableEq α]

omit [DecidableEq α] in
theorem nat_card_centralizer_conj (g r : α) :
    Nat.card (centralizer ({g * r * g⁻¹} : Set α)) = Nat.card (centralizer ({r} : Set α)) := by
  refine Nat.card_congr ⟨fun y => ⟨g⁻¹ * y * g, ?_⟩, fun y => ⟨g * y * g⁻¹, ?_⟩, fun y => ?_,
    fun y => ?_⟩
  · have hy := mem_centralizer_singleton_iff.1 y.2
    rw [mem_centralizer_singleton_iff]
    calc g⁻¹ * ↑y * g * r = g⁻¹ * (↑y * (g * r * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * r * g⁻¹ * ↑y) * g := by rw [hy]
      _ = r * (g⁻¹ * ↑y * g) := by group
  · have hy := mem_centralizer_singleton_iff.1 y.2
    rw [mem_centralizer_singleton_iff]
    calc g * ↑y * g⁻¹ * (g * r * g⁻¹) = g * (↑y * r) * g⁻¹ := by group
      _ = g * (r * ↑y) * g⁻¹ := by rw [hy]
      _ = g * r * g⁻¹ * (g * ↑y * g⁻¹) := by group
  · exact Subtype.ext (by group)
  · exact Subtype.ext (by group)

end

section

open Subgroup Equiv
variable {G : Type} [Group G] [Finite G] {a : G}

omit [Finite G] in
theorem card_inf_conj (g a b : G) :
    Nat.card ↥(centralizer ({g * a * g⁻¹} : Set G) ⊓ centralizer ({g * b * g⁻¹} : Set G)) =
      Nat.card ↥(centralizer ({a} : Set G) ⊓ centralizer ({b} : Set G)) := by
  have key1 : ∀ (c : G) (e : G), c * (g * e * g⁻¹) = (g * e * g⁻¹) * c →
      g⁻¹ * c * g ∈ centralizer ({e} : Set G) := by
    intro c e h
    rw [mem_centralizer_singleton_iff]
    calc g⁻¹ * c * g * e = g⁻¹ * (c * (g * e * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * e * g⁻¹) * c) * g := by rw [h]
      _ = e * (g⁻¹ * c * g) := by group
  have key2 : ∀ (c : G) (e : G), c * e = e * c →
      g * c * g⁻¹ ∈ centralizer ({g * e * g⁻¹} : Set G) := by
    intro c e h
    rw [mem_centralizer_singleton_iff]
    calc g * c * g⁻¹ * (g * e * g⁻¹) = g * (c * e) * g⁻¹ := by group
      _ = g * (e * c) * g⁻¹ := by rw [h]
      _ = (g * e * g⁻¹) * (g * c * g⁻¹) := by group
  refine Nat.card_congr
    { toFun := fun c => ⟨g⁻¹ * c.1 * g, Subgroup.mem_inf.2
        ⟨key1 c.1 a (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 c.2).1),
          key1 c.1 b (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 c.2).2)⟩⟩
      invFun := fun c => ⟨g * c.1 * g⁻¹, Subgroup.mem_inf.2
        ⟨key2 c.1 a (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 c.2).1),
          key2 c.1 b (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 c.2).2)⟩⟩
      left_inv := fun c => Subtype.ext (by group)
      right_inv := fun c => Subtype.ext (by group) }

end

section

open scoped ComplexConjugate
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem card_setOf_isConj_mul_card_centralizer (a : G) :
    Nat.card {g : G | IsConj g a} * Nat.card (Subgroup.centralizer ({a} : Set G)) = Nat.card G := by
  have hsub : {g : G | IsConj g a} = MulAction.orbit (ConjAct G) a := by
    ext g; simp [ConjAct.mem_orbit_conjAct]
  rw [hsub, Subgroup.nat_card_centralizer_nat_card_stabilizer, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem normalizer_eq_centralizer_of_card_two {A : Subgroup G} (hA : Nat.card A = 2) :
    Subgroup.normalizer (A : Set G) = Subgroup.centralizer (A : Set G) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le_normalizer _)
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  by_cases ha1 : a = 1
  · rw [ha1, one_mul, mul_one]
  · have hga : g * a * g⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.mp hg a).mp ha
    have hga1 : g * a * g⁻¹ ≠ 1 := fun h1 => ha1 (by
      calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group)
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : ↥A)).mp hA
    have e1 : (⟨g * a * g⁻¹, hga⟩ : ↥A) = y :=
      hy _ fun h => hga1 (congrArg Subtype.val h)
    have e2 : (⟨a, ha⟩ : ↥A) = y := hy _ fun h => ha1 (congrArg Subtype.val h)
    have e : g * a * g⁻¹ = a := congrArg Subtype.val (e1.trans e2.symm)
    calc a * g = g * a * g⁻¹ * g := by rw [e]
      _ = g * a := by group

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G] {x : G}

omit [Finite G] in
theorem card_centralizer_conj' (x g : G) :
    Nat.card ↥(centralizer ({g * x * g⁻¹} : Set G)) = Nat.card ↥(centralizer ({x} : Set G)) := by
  apply Nat.card_congr
  refine ⟨fun a => ⟨g⁻¹ * (a : G) * g, ?_⟩, fun b => ⟨g * (b : G) * g⁻¹, ?_⟩, ?_, ?_⟩
  · have ha := Subgroup.mem_centralizer_singleton_iff.1 a.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc g⁻¹ * (a : G) * g * x = g⁻¹ * ((a : G) * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * (a : G)) * g := by rw [ha]
      _ = x * (g⁻¹ * (a : G) * g) := by group
  · have hb := Subgroup.mem_centralizer_singleton_iff.1 b.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc g * (b : G) * g⁻¹ * (g * x * g⁻¹) = g * ((b : G) * x) * g⁻¹ := by group
      _ = g * (x * (b : G)) * g⁻¹ := by rw [hb]
      _ = (g * x * g⁻¹) * (g * (b : G) * g⁻¹) := by group
  · intro a
    apply Subtype.ext
    show g * (g⁻¹ * (a : G) * g) * g⁻¹ = a
    group
  · intro b
    apply Subtype.ext
    show g⁻¹ * (g * (b : G) * g⁻¹) * g = b
    group

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X] [Finite X] {t : X} (htt : t * t = 1) (ht1 : t ≠ 1)

omit [Finite X] in
theorem card_zpowers_of_sq (htt : t * t = 1) (ht1 : t ≠ 1) : Nat.card (zpowers t) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact htt) ht1

end

section

open scoped Pointwise
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem card_map_mk_of_inf_eq_bot (P : Subgroup Y) [P.Normal] {S : Subgroup Y} (hS : S ⊓ P = ⊥) :
    Nat.card (S.map (QuotientGroup.mk' P)) = Nat.card S := by
  have hf : Function.Injective ((QuotientGroup.mk' P).comp S.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx2 : QuotientGroup.mk' P (x : Y) = 1 := hx
    have hxP : (x : Y) ∈ P := (QuotientGroup.eq_one_iff _).1 hx2
    have hxSP : (x : Y) ∈ S ⊓ P := ⟨x.2, hxP⟩
    rw [hS, Subgroup.mem_bot] at hxSP
    exact Subtype.ext hxSP
  have hr : ((QuotientGroup.mk' P).comp S.subtype).range = S.map (QuotientGroup.mk' P) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hr]
  exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem card_centralizer_map_equiv {Y : Type*} [Group Y] (e : G ≃* Y) (u : G) :
    Nat.card (centralizer ({e u} : Set Y)) = Nat.card (centralizer ({u} : Set G)) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)).symm
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩

theorem card_zpowers_of_cube_one {b : G} (hb3 : b ^ 3 = 1) (hb1 : b ≠ 1) :
    Nat.card (Subgroup.zpowers b) = 3 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime hb3 hb1

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem eq_sup_zpowers_of_card_eq {V F : Subgroup G} (hFV : F ≤ V)
    (hcard : Nat.card V = 2 * Nat.card F) {v : G} (hv : v ∈ V) (hvF : v ∉ F) :
    V = F ⊔ zpowers v := by
  have hSV : F ⊔ zpowers v ≤ V := sup_le hFV (zpowers_le.2 hv)
  have h1 : Nat.card F ∣ Nat.card ↥(F ⊔ zpowers v) := Subgroup.card_dvd_of_le le_sup_left
  have h2 : Nat.card ↥(F ⊔ zpowers v) ∣ Nat.card V := Subgroup.card_dvd_of_le hSV
  obtain ⟨d, hd⟩ := h1
  have hFpos : 0 < Nat.card F := Nat.card_pos
  have h3 : d ∣ 2 := by
    rw [hd, hcard] at h2
    exact Nat.dvd_of_mul_dvd_mul_left hFpos (by rwa [mul_comm 2 (Nat.card F)] at h2)
  rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
  · exfalso
    rw [h, mul_one] at hd
    have hFS : F = F ⊔ zpowers v := Subgroup.eq_of_le_of_card_ge le_sup_left hd.le
    exact hvF (hFS ▸ Subgroup.mem_sup_right (mem_zpowers v))
  · symm
    refine Subgroup.eq_of_le_of_card_ge hSV ?_
    rw [hd, h, hcard, mul_comm]

end

section

open scoped commutatorElement
open Subgroup
variable {Q : Type} [Group Q]

theorem apply_eq_of_mem_center (hc : Nat.card (center Q) = 2) (φ : MulAut Q) {z : Q}
    (hz : z ∈ center Q) : φ z = z := by
  have hφz : φ z ∈ center Q := by
    rw [Subgroup.mem_center_iff]
    intro r
    obtain ⟨s, rfl⟩ := φ.surjective r
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz s]
  by_cases h1 : z = 1
  · rw [h1, map_one]
  · obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : center Q)).1 hc
    have hne : (⟨φ z, hφz⟩ : center Q) ≠ 1 := fun h => h1 (φ.injective
      ((congrArg Subtype.val h).trans (map_one φ).symm))
    have hne' : (⟨z, hz⟩ : center Q) ≠ 1 := fun h => h1 (congrArg Subtype.val h)
    exact congrArg Subtype.val ((hy _ hne).trans (hy _ hne').symm)

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

end

section

open scoped commutatorElement
open scoped IsMulCommutative
open Subgroup
variable {G : Type*} [Group G]

theorem comm_inf_centralizer_eq_bot [Finite G] {B K : Subgroup G}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) (hBK : B ≤ normalizer (K : Set G))
    (hcop : Nat.Coprime (Nat.card B) (Nat.card K)) :
    ⁅B, K⁆ ⊓ centralizer (B : Set G) = ⊥ := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have _ : IsMulCommutative K := ⟨⟨fun x y => Subtype.ext (hK x x.2 y y.2)⟩⟩
  have hconj : ∀ b ∈ B, ∀ k ∈ K, b * k * b⁻¹ ∈ K := fun b hb k hk =>
    (mem_normalizer_iff.mp (hBK hb) k).mp hk
  let f : B → K → K := fun b k => ⟨(b : G) * k * (b : G)⁻¹, hconj b b.2 k k.2⟩
  have hfmul : ∀ b k₁ k₂, f b (k₁ * k₂) = f b k₁ * f b k₂ := fun b k₁ k₂ =>
    Subtype.ext (by simp only [f, Subgroup.coe_mul]; group)
  let σ : K →* K := MonoidHom.mk' (fun k => ∏ b : B, f b k) fun k₁ k₂ => by
    show ∏ b, f b (k₁ * k₂) = (∏ b, f b k₁) * ∏ b, f b k₂
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => hfmul b k₁ k₂
  have hσ : ∀ k, σ k = ∏ b : B, f b k := fun k => rfl
  have hker : ⁅B, K⁆ ≤ σ.ker.map K.subtype := by
    rw [Subgroup.commutator_le]
    intro b hb k hk
    refine ⟨⟨b * k * b⁻¹, hconj b hb k hk⟩ * ⟨k, hk⟩⁻¹, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, hσ, hσ]
      exact Fintype.prod_equiv (Equiv.mulRight (⟨b, hb⟩ : B)) _ _ fun c =>
        Subtype.ext (by simp only [f, Equiv.coe_mulRight, Subgroup.coe_mul, mul_inv_rev]; group)
    · simp [commutatorElement_def]
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxc, hxB⟩ := Subgroup.mem_inf.mp hx
  obtain ⟨k, hk, rfl⟩ := hker hxc
  have hfix : ∀ b : B, f b k = k := fun b => Subtype.ext (by
    have hb : (b : G) * k = k * b := mem_centralizer_iff.mp hxB b b.2
    show (b : G) * k * (b : G)⁻¹ = k
    rw [hb, mul_inv_cancel_right])
  have h1 : k ^ Fintype.card B = 1 := by
    rw [← MonoidHom.mem_ker.mp hk, hσ]
    simp only [hfix, Finset.prod_const, Finset.card_univ]
  have h2 : k ^ Nat.card K = 1 := pow_card_eq_one'
  have h3 := (pow_gcd_eq_one (a := k)).mpr ⟨h1, h2⟩
  rw [← Nat.card_eq_fintype_card, Nat.Coprime.gcd_eq_one hcop, pow_one] at h3
  rw [h3, Subgroup.mem_bot]
  rfl

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem card_centralizer_singleton_equiv {X : Type} [Group X] (e : G ≃* X) (x : G) :
    Nat.card (Subgroup.centralizer ({e x} : Set X)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨e.symm z, ?_⟩
      invFun := fun w => ⟨e w, ?_⟩
      left_inv := fun z => ?_
      right_inv := fun w => ?_ }
  · have hz : Commute (z : X) (e x) := Subgroup.mem_centralizer_singleton_iff.1 z.2
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    have h := congrArg e.symm hz
    simpa only [map_mul, MulEquiv.symm_apply_apply] using h
  · have hw : Commute (w : G) x := Subgroup.mem_centralizer_singleton_iff.1 w.2
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    simpa using congrArg e hw
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

theorem card_le_sq_card_centralizer [Finite G] {Z : Subgroup G} {x : G}
    (hZc : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hZ2 : ∀ z ∈ Z, z * z = 1) (hx2 : x * x = 1)
    (hxN : ∀ z ∈ Z, x * z * x⁻¹ ∈ Z) :
    Nat.card Z ≤ Nat.card ↥(Z ⊓ Subgroup.centralizer ({x} : Set G)) ^ 2 := by
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  let φ : G → G := fun z => x * z * x⁻¹ * z⁻¹
  have hφZ : ∀ a ∈ Z, φ a ∈ Z := fun a ha => Z.mul_mem (hxN a ha) (Z.inv_mem ha)
  have hφmul : ∀ a ∈ Z, ∀ b ∈ Z, φ (a * b) = φ a * φ b := by
    intro a ha b hb
    have h := hZc _ (Z.mul_mem (hxN b hb) (Z.inv_mem hb)) _ (Z.inv_mem ha)
    show x * (a * b) * x⁻¹ * (a * b)⁻¹ = (x * a * x⁻¹ * a⁻¹) * (x * b * x⁻¹ * b⁻¹)
    calc x * (a * b) * x⁻¹ * (a * b)⁻¹
        = (x * a * x⁻¹) * (((x * b * x⁻¹) * b⁻¹) * a⁻¹) := by group
      _ = (x * a * x⁻¹) * (a⁻¹ * ((x * b * x⁻¹) * b⁻¹)) := by rw [h]
      _ = (x * a * x⁻¹ * a⁻¹) * (x * b * x⁻¹ * b⁻¹) := by group
  let f : ↥Z →* ↥Z := MonoidHom.mk' (fun z => ⟨φ z, hφZ z z.2⟩)
    (fun a b => Subtype.ext (hφmul a a.2 b b.2))
  have hcard : Nat.card ↥Z = Nat.card ↥f.ker * Nat.card ↥f.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hker : ∀ z : ↥Z, z ∈ f.ker → (z : G) ∈ Z ⊓ Subgroup.centralizer ({x} : Set G) := by
    intro z hz
    refine ⟨z.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have h1 : φ z = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
    have h2 : x * z * x⁻¹ = z := by
      have : x * z * x⁻¹ * z⁻¹ = 1 := h1
      exact mul_inv_eq_one.mp this
    have := mul_inv_eq_iff_eq_mul.mp h2
    exact this.symm
  have hrange : ∀ w : ↥Z, w ∈ f.range → (w : G) ∈ Z ⊓ Subgroup.centralizer ({x} : Set G) := by
    rintro w ⟨z, rfl⟩
    refine ⟨(f z).2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have hw2 : φ z * φ z = 1 := hZ2 _ (hφZ z z.2)
    have e : x * φ z * x⁻¹ = (φ z)⁻¹ := by
      simp only [φ]
      rw [hxinv]
      have e3 : (x * (z : G) * x * (z : G)⁻¹)⁻¹ = (z : G) * x⁻¹ * (z : G)⁻¹ * x⁻¹ := by group
      rw [e3, hxinv]
      calc x * (x * ↑z * x * (↑z)⁻¹) * x = (x * x) * ↑z * x * (↑z)⁻¹ * x := by group
        _ = (z : G) * x * (z : G)⁻¹ * x := by rw [hx2, one_mul]
    have e2 : (φ z)⁻¹ = φ z := inv_eq_of_mul_eq_one_right hw2
    rw [e2] at e
    exact (mul_inv_eq_iff_eq_mul.mp e).symm
  have h1 : Nat.card ↥f.ker ≤ Nat.card ↥(Z ⊓ Subgroup.centralizer ({x} : Set G)) := by
    refine Nat.card_le_card_of_injective (fun z => ⟨(z.1 : G), hker z.1 z.2⟩) ?_
    intro a b hab
    have h := congrArg Subtype.val hab
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have h2 : Nat.card ↥f.range ≤ Nat.card ↥(Z ⊓ Subgroup.centralizer ({x} : Set G)) := by
    refine Nat.card_le_card_of_injective (fun w => ⟨(w.1 : G), hrange w.1 w.2⟩) ?_
    intro a b hab
    have h := congrArg Subtype.val hab
    apply Subtype.ext
    apply Subtype.ext
    exact h
  rw [hcard, sq]
  exact Nat.mul_le_mul h1 h2

theorem card_zpowers_of_involution {c : G} (hc : c * c = 1) (hc1 : c ≠ 1) :
    Nat.card ↥(Subgroup.zpowers c) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact hc) hc1

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem card_zpowers_sup_zpowers_le {x y : G} (hxy : x * y = y * x) (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) :
    Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y) ≤ 9 := by
  have hle : Subgroup.zpowers x ≤ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup G) : Set G) := by
    refine (Subgroup.zpowers_le).2 (Subgroup.centralizer_le_normalizer _ ?_)
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact ((Commute.zpow_left (show Commute y x from hxy.symm) i)).eq
  have hcoe := Subgroup.coe_mul_of_left_le_normalizer_right _ _ hle
  let f : ↥(Subgroup.zpowers x) × ↥(Subgroup.zpowers y) → ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y) :=
    fun p => ⟨p.1 * p.2, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ ((Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup G) : Set G) := hz
    rw [hcoe] at hz'
    obtain ⟨u, hu, v, hv, rfl⟩ := hz'
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have h1 := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers] at h1
  have hx3 : orderOf x ≤ 3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hx)
  have hy3 : orderOf y ≤ 3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hy)
  nlinarith

omit [Finite G] in
theorem exists_zpowers_involution_of_sq_mem {x : G} {N : Subgroup G} (hN : Odd (Nat.card N))
    (hx2 : x * x ∈ N) : ∃ u ∈ Subgroup.zpowers x, u * u = 1 ∧ u * x⁻¹ ∈ N := by
  obtain ⟨k, hk⟩ := hN
  have h1 : (⟨x * x, hx2⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
  have h2 : (x * x) ^ Nat.card N = 1 := congrArg Subtype.val h1
  refine ⟨x ^ Nat.card N, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _, ?_, ?_⟩
  · calc x ^ Nat.card N * x ^ Nat.card N = (x * x) ^ Nat.card N := by
          rw [← pow_add, ← two_mul, pow_mul, sq]
      _ = 1 := h2
  · have : x ^ Nat.card N * x⁻¹ = (x * x) ^ k := by
      rw [hk, pow_succ, mul_inv_cancel_right, pow_mul, sq]
    rw [this]
    exact Subgroup.pow_mem _ (by
      have : (x * x) ∈ N := hx2
      exact this) _

theorem v_sup_eq_of_index_three {M P : Subgroup G} (hMP : M ≤ P) (hc : Nat.card P = 3 * Nat.card M)
    {c : G} (hcP : c ∈ P) (hcM : c ∉ M) : M ⊔ Subgroup.zpowers c = P := by
  have hle : M ⊔ Subgroup.zpowers c ≤ P :=
    sup_le hMP ((Subgroup.zpowers_le).mpr hcP)
  have h1 : Nat.card M ∣ Nat.card (M ⊔ Subgroup.zpowers c : Subgroup G) :=
    Subgroup.card_dvd_of_le le_sup_left
  have h2 : Nat.card (M ⊔ Subgroup.zpowers c : Subgroup G) ∣ Nat.card P :=
    Subgroup.card_dvd_of_le hle
  obtain ⟨s, hs⟩ := h1
  have hMpos : 0 < Nat.card M := Nat.card_pos
  rw [hs, hc] at h2
  have h3 : s ∣ 3 := by
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by nlinarith [hMpos]⟩
  have hne : M ≠ M ⊔ Subgroup.zpowers c := by
    intro h
    apply hcM
    rw [h]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers c)
  have hs1 : s ≠ 1 := by
    intro h
    apply hne
    refine Subgroup.eq_of_le_of_card_ge le_sup_left ?_
    rw [hs, h, mul_one]
  have hs3 : s = 3 := by
    have : s ∣ 3 := h3
    rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h
    · exact absurd h hs1
    · exact h
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hs, hs3, hc, mul_comm])

end

section

open scoped commutatorElement
variable {L : Type*} [Group L]

theorem exists_mem_center_ne_one (hZ : Nat.card (Subgroup.center L) = 3) :
    ∃ z ∈ Subgroup.center L, z ≠ 1 := by
  by_contra h
  have hbot : Subgroup.center L = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun z hz => by_contra fun hne => h ⟨z, hz, hne⟩
  rw [hbot, Subgroup.card_bot] at hZ
  omega

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

theorem eq_one_of_sq_eq_one_of_mem_center [Finite Y] (hZ : Odd (Nat.card (Subgroup.center Y)))
    {u : Y} (hu : u ∈ Subgroup.center Y) (hsq : u ^ 2 = 1) : u = 1 := by
  obtain ⟨k, hk⟩ := hZ
  have hord : (⟨u, hu⟩ : Subgroup.center Y) ^ (2 * k + 1) = 1 := by
    rw [← hk]; exact pow_card_eq_one'
  have h1 : u ^ (2 * k + 1) = 1 := by simpa using congrArg (fun x : Subgroup.center Y => (x : Y)) hord
  have : u ^ (2 * k + 1) = u := by
    calc u ^ (2 * k + 1) = (u ^ 2) ^ k * u := by rw [← pow_mul, ← pow_succ]
      _ = u := by rw [hsq]; simp
  rw [← this, h1]

end

section

open scoped commutatorElement Matrix
variable {G : Type*} [Group G] {z : G}

theorem natCard_centralizer_inf_conj {g : G} (hg : g ∈ Subgroup.centralizer ({z} : Set G)) (a : G) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set G) ⊓
        Subgroup.centralizer ({g * a * g⁻¹} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({z} : Set G) ⊓ Subgroup.centralizer ({a} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun d => ⟨g⁻¹ * d * g, ?_⟩
      invFun := fun d => ⟨g * d * g⁻¹, ?_⟩
      left_inv := fun d => Subtype.ext (by group)
      right_inv := fun d => Subtype.ext (by group) }
  · obtain ⟨hdC, hd⟩ := Subgroup.mem_inf.1 d.2
    have hd' : (d : G) * (g * a * g⁻¹) = g * a * g⁻¹ * d :=
      Subgroup.mem_centralizer_singleton_iff.1 hd
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem hg) hdC) hg,
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    calc g⁻¹ * (d : G) * g * a = g⁻¹ * ((d : G) * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * a * g⁻¹ * (d : G)) * g := by rw [hd']
      _ = a * (g⁻¹ * (d : G) * g) := by group
  · obtain ⟨hdC, hd⟩ := Subgroup.mem_inf.1 d.2
    have hd' : (d : G) * a = a * d := Subgroup.mem_centralizer_singleton_iff.1 hd
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg hdC) (inv_mem hg),
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    calc g * (d : G) * g⁻¹ * (g * a * g⁻¹) = g * ((d : G) * a) * g⁻¹ := by group
      _ = g * (a * (d : G)) * g⁻¹ := by rw [hd']
      _ = g * a * g⁻¹ * (g * (d : G) * g⁻¹) := by group

end

section

variable {G : Type*} [Group G]

theorem orbit_stab_bound [Finite G] (K : Subgroup G) (b : G) (n : ℕ) (t : ℕ → G)
    (ht : ∀ k < n, t k ∈ K)
    (hd : ∀ k < n, ∀ k' < n, t k * b * (t k)⁻¹ = t k' * b * (t k')⁻¹ → k = k') :
    n * Nat.card ↥(K ⊓ Subgroup.centralizer {b}) ≤ Nat.card ↥K := by
  classical
  have hs : ∀ s : ↥(K ⊓ Subgroup.centralizer {b}), (s : G) * b * (s : G)⁻¹ = b := by
    intro s
    have := Subgroup.mem_centralizer_iff.1 s.2.2 b (Set.mem_singleton b)
    rw [mul_inv_eq_iff_eq_mul]
    exact this.symm
  let f : Fin n × ↥(K ⊓ Subgroup.centralizer {b}) → ↥K := fun p =>
    ⟨t p.1 * p.2, K.mul_mem (ht _ p.1.2) p.2.2.1⟩
  have hf : Function.Injective f := by
    rintro ⟨k, s⟩ ⟨k', s'⟩ h
    have h1 : t k * (s : G) = t k' * (s' : G) := congrArg Subtype.val h
    have h2 : t k * b * (t k)⁻¹ = t k' * b * (t k')⁻¹ := by
      calc t k * b * (t k)⁻¹ = t k * ((s : G) * b * (s : G)⁻¹) * (t k)⁻¹ := by rw [hs]
        _ = (t k * (s : G)) * b * (t k * (s : G))⁻¹ := by group
        _ = (t k' * (s' : G)) * b * (t k' * (s' : G))⁻¹ := by rw [h1]
        _ = t k' * ((s' : G) * b * (s' : G)⁻¹) * (t k')⁻¹ := by group
        _ = t k' * b * (t k')⁻¹ := by rw [hs]
    have hk : k = k' := Fin.ext (hd k k.2 k' k'.2 h2)
    subst hk
    have : (s : G) = s' := mul_left_cancel h1
    rw [Subtype.ext this]
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_prod] using this

end

section

variable {G : Type*} [Group G] [Finite G]

theorem card_le_sq_centralizer {V : Subgroup G} (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hsq : ∀ x ∈ V, x * x = 1) {w : G} (hw : w * w = 1) (hwV : ∀ x ∈ V, w * x * w⁻¹ ∈ V) :
    Nat.card V ≤ Nat.card ↥(V ⊓ Subgroup.centralizer ({w} : Set G)) ^ 2 := by
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  let δ : ↥V →* ↥V := MonoidHom.mk' (fun x => ⟨x * (w * x * w⁻¹), V.mul_mem x.2 (hwV x x.2)⟩)
    (by
      intro x y
      apply Subtype.ext
      show (x : G) * y * (w * ((x : G) * y) * w⁻¹) =
        ((x : G) * (w * x * w⁻¹)) * ((y : G) * (w * y * w⁻¹))
      have hc := hcomm y y.2 _ (hwV x x.2)
      calc (x : G) * y * (w * ((x : G) * y) * w⁻¹)
          = x * y * ((w * x * w⁻¹) * (w * y * w⁻¹)) := by group
        _ = x * (y * (w * x * w⁻¹)) * (w * y * w⁻¹) := by group
        _ = x * ((w * x * w⁻¹) * y) * (w * y * w⁻¹) := by rw [hc]
        _ = ((x : G) * (w * x * w⁻¹)) * ((y : G) * (w * y * w⁻¹)) := by group)
  set C : Subgroup ↥V := (V ⊓ Subgroup.centralizer ({w} : Set G)).subgroupOf V with hC
  have hker : δ.ker ≤ C := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx' : (x : G) * (w * x * w⁻¹) = 1 := congrArg Subtype.val hx
    have hconj : w * (x : G) * w⁻¹ = x := by
      have h1 : w * (x : G) * w⁻¹ = (x : G)⁻¹ := eq_inv_of_mul_eq_one_right hx'
      have h2 : (x : G)⁻¹ = x := inv_eq_of_mul_eq_one_right (hsq x x.2)
      rw [h1, h2]
    rw [hC, Subgroup.mem_subgroupOf]
    refine ⟨x.2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    calc (x : G) * w = (w * x * w⁻¹) * w := by rw [hconj]
      _ = w * x := by group
  have hrange : δ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    rw [hC, Subgroup.mem_subgroupOf]
    refine ⟨(δ x).2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    show ((x : G) * (w * x * w⁻¹)) * w = w * ((x : G) * (w * x * w⁻¹))
    have hc := hcomm x x.2 _ (hwV x x.2)
    calc ((x : G) * (w * x * w⁻¹)) * w = w * x * w⁻¹ * x * w := by rw [← hc]
      _ = w * x * w⁻¹ * (w * (w * x * w⁻¹) * w⁻¹) * w := by
          have : w * (w * (x : G) * w⁻¹) * w⁻¹ = x := by
            rw [hwi]
            have : w * (w * (x : G) * w) * w = (w * w) * x * (w * w) := by group
            rw [this, hw]
            group
          rw [this]
      _ = w * ((x : G) * (w * x * w⁻¹)) := by group
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup δ.ker
  have hq : Nat.card (↥V ⧸ δ.ker) = Nat.card δ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange δ).toEquiv
  have hC1 : Nat.card δ.ker ≤ Nat.card C := Subgroup.card_le_of_le hker
  have hC2 : Nat.card δ.range ≤ Nat.card C := Subgroup.card_le_of_le hrange
  have hC3 : Nat.card C = Nat.card ↥(V ⊓ Subgroup.centralizer ({w} : Set G)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [hcard, hq, pow_two, ← hC3]
  exact Nat.mul_le_mul hC2 hC1

end

section

variable {G : Type} [Group G] [Finite G]

theorem closure_pair_eq_of_card {R : Subgroup G} {u r : G} (huR : u ∈ R)
    (hcard : Nat.card R = 2 * Nat.card (Subgroup.zpowers u)) (hrR : r ∈ R)
    (hrU : r ∉ Subgroup.zpowers u) : R = Subgroup.closure {u, r} := by
  set H := Subgroup.closure ({u, r} : Set G) with hH
  have hHR : H ≤ R := (Subgroup.closure_le R).mpr (by
    rintro x (rfl | rfl)
    · exact huR
    · exact hrR)
  have hUH : Subgroup.zpowers u ≤ H :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert u _))
  have hrH : r ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem u rfl)
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hUH
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hHR
  have hpos : 0 < Nat.card (Subgroup.zpowers u) := Nat.card_pos
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    have e := Subgroup.eq_of_le_of_card_ge hUH hk.le
    rw [← e] at hrH
    exact hrU hrH
  have hkm : k * m = 2 := by
    have := hcard
    rw [hm, hk, mul_assoc] at this
    have h2 : Nat.card (Subgroup.zpowers u) * (k * m) = Nat.card (Subgroup.zpowers u) * 2 := by
      rw [this]
      ring
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  have hm1 : m = 1 := by
    rcases Nat.dvd_prime Nat.prime_two |>.mp ⟨k, by rw [← hkm, mul_comm]⟩ with h | h
    · exact h
    · exfalso
      rw [h] at hkm
      have : k = 1 := by omega
      exact hk1 this
  rw [hm1, mul_one] at hm
  exact (Subgroup.eq_of_le_of_card_ge hHR hm.le).symm

theorem exists_gen_of_card_three {Φ : Subgroup G} (hΦ3 : Nat.card Φ = 3) :
    ∃ z ∈ Φ, z ≠ 1 ∧ z ^ 3 = 1 ∧ Subgroup.zpowers z = Φ := by
  have hΦ1 : Φ ≠ ⊥ := fun h0 => by rw [h0, Subgroup.card_bot] at hΦ3; norm_num at hΦ3
  obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hΦ1
  have hz1' : z ≠ 1 := fun h0 => hz1 (Subtype.ext h0)
  have hz3 : z ^ 3 = 1 := by
    have h1 : (⟨z, hz⟩ : ↥Φ) ^ Nat.card ↥Φ = 1 := pow_card_eq_one'
    rw [hΦ3] at h1
    simpa using congrArg Subtype.val h1
  refine ⟨z, hz, hz1', hz3, ?_⟩
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) ?_
  rw [hΦ3, Nat.card_zpowers]
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hz3) with h4 | h4
  · exact absurd (orderOf_eq_one_iff.mp h4) hz1'
  · rw [h4]

omit [Finite G] in
theorem mem_centralizer_of_card_two {A : Subgroup G} (hA : Nat.card A = 2) {g : G}
    (hg : g ∈ Subgroup.normalizer (A : Set G)) : g ∈ Subgroup.centralizer (A : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  by_cases ha1 : a = 1
  · rw [ha1, one_mul, mul_one]
  have hga : g * a * g⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.mp hg a).mp ha
  obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : ↥A)).mp hA
  have h1 := hu ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
  have h2 := hu ⟨g * a * g⁻¹, hga⟩ (fun h => ha1 (by
    have h3 := congrArg Subtype.val h
    change g * a * g⁻¹ = 1 at h3
    calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
      _ = 1 := by rw [h3]; group))
  have h4 : g * a * g⁻¹ = a := congrArg Subtype.val (h2.trans h1.symm)
  calc a * g = (g * a * g⁻¹) * g := by rw [h4]
    _ = g * a := by group

theorem sq_mem_of_card_eq {R Q : Subgroup G} {u : G} (huR : Subgroup.zpowers u ≤ R)
    (hcard : Nat.card R = 2 * Nat.card (Subgroup.zpowers u)) (hQR : Q ≤ R)
    (hQu : Nat.card Q = Nat.card (Subgroup.zpowers u)) : u ^ 2 ∈ Q := by
  set U := Subgroup.zpowers u with hU
  have hUpos : 0 < Nat.card U := Nat.card_pos
  have h1 : U.relIndex R = 2 := by
    have := Subgroup.relIndex_mul_card (H := U) (K := R)
    rw [inf_eq_left.mpr huR, hcard] at this
    exact Nat.eq_of_mul_eq_mul_right hUpos (by rw [this])
  have h2 : U.relIndex Q ≤ 2 := h1 ▸ Subgroup.relIndex_le_of_le_right hQR (by omega)
  have h3 := Subgroup.relIndex_mul_card (H := U) (K := Q)
  have h4 := Subgroup.relIndex_mul_card (H := Q) (K := U)
  have hpos : 0 < Nat.card ↥(Q ⊓ U) := Nat.card_pos
  have h5 : Q.relIndex U = U.relIndex Q := by
    rw [inf_comm, hQu] at h3
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h4, h3])
  have huU : u ∈ U := Subgroup.mem_zpowers u
  have h6 : Q.relIndex U = 1 ∨ Q.relIndex U = 2 := by
    have h0 : Q.relIndex U ≠ 0 := by
      intro h
      rw [h, zero_mul] at h4
      exact hUpos.ne' h4.symm
    omega
  rcases h6 with h6 | h6
  · have hT : Q.subgroupOf U = ⊤ := Subgroup.index_eq_one.mp h6
    have : (⟨u, huU⟩ : U) ∈ Q.subgroupOf U := hT ▸ Subgroup.mem_top _
    exact Q.pow_mem (Subgroup.mem_subgroupOf.mp this) 2
  · have := Subgroup.sq_mem_of_index_two h6 ⟨u, huU⟩
    exact Subgroup.mem_subgroupOf.mp this

end

section

variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem card_quotient_center_map {T : Type} [Group T] (φ : K ≃* T) (J : Subgroup K) :
    Nat.card (↥(J.map (φ : K →* T)) ⧸ Subgroup.center ↥(J.map (φ : K →* T))) =
      Nat.card (↥J ⧸ Subgroup.center ↥J) := by
  let e : ↥J ≃* ↥(J.map (φ : K →* T)) := J.equivMapOfInjective (φ : K →* T) φ.injective
  exact (Nat.card_congr (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)).toEquiv).symm

end

section

variable {X : Type} [Group X]

theorem eq_of_mk_eq_of_sq (hZ : Odd (Nat.card (Subgroup.center X))) {a b : X} (ha : a * a = 1)
    (hb : b * b = 1) (h : (a : X ⧸ Subgroup.center X) = b) : a = b := by
  rw [QuotientGroup.eq] at h
  set z := a⁻¹ * b with hz
  have hb' : b = a * z := by rw [hz, mul_inv_cancel_left]
  have hza : a * z = z * a := Subgroup.mem_center_iff.mp h a
  have hz2 : z * z = 1 := by
    have : b * b = a * a * (z * z) := by
      rw [hb', show a * z * (a * z) = a * (z * a) * z by group, ← hza]
      group
    rw [hb, ha, one_mul] at this
    exact this.symm
  have hdvd2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hz2])
  have hdvdZ : orderOf z ∣ Nat.card (Subgroup.center X) := by
    rw [← Subgroup.orderOf_mk z h]
    exact orderOf_dvd_natCard _
  have h1 : orderOf z = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h1
    · exact h1
    · rw [h1] at hdvdZ
      exact absurd (even_iff_two_dvd.mpr hdvdZ) (Nat.not_even_iff_odd.mpr hZ)
  rw [hb', orderOf_eq_one_iff.mp h1, mul_one]

end

section

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem card_map_eq_of_inf_eq_bot {Q U : Subgroup X} [Q.Normal] (h : Q ⊓ U = ⊥) :
    Nat.card (U.map (QuotientGroup.mk' Q)) = Nat.card U := by
  have h' := Subgroup.relIndex_mul_card (QuotientGroup.mk' Q).ker U
  rw [Subgroup.relIndex_ker, QuotientGroup.ker_mk', h, Subgroup.card_bot, mul_one] at h'
  exact h'

end

section

open scoped commutatorElement in
open Subgroup in
lemma card_centralizer_extraspecial {H : Type*} [Group H] [Finite H]
    (hcent : Nat.card (Subgroup.center H) = 2)
    (hcomm : _root_.commutator H ≤ Subgroup.center H)
    (hcard : Nat.card H = 2 ^ 9) {a : H} (ha_not_cent : a ∉ Subgroup.center H) :
    Nat.card (Subgroup.centralizer ({a} : Set H)) = 2 ^ 8 := by
  obtain ⟨w, hw, huniq⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center H)).mp hcent
  have hw1 : (w : H) ≠ 1 := fun h => hw (Subtype.ext h)
  have hcenter : ∀ c : H, c ∈ Subgroup.center H → c ≠ 1 → c = (w : H) := fun c hc hc1 =>
    Subtype.ext_iff.mp (huniq ⟨c, hc⟩ (by simpa using hc1))
  have hcomm_u : ∀ c : H, c * a * c⁻¹ = a ∨ c * a * c⁻¹ = (w : H) * a := by
    intro c
    have hc : ⁅c, a⁆ ∈ Subgroup.center H :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top a))
    have key : c * a * c⁻¹ = ⁅c, a⁆ * a := by
      rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul]
    rcases eq_or_ne ⁅c, a⁆ 1 with h1 | h1
    · left; rw [key, h1, one_mul]
    · right; rw [key, hcenter _ hc h1]
  have hnc : ∃ c : H, c * a * c⁻¹ ≠ a := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine ha_not_cent ?_
    rw [Subgroup.mem_center_iff]
    intro x
    rw [← commutatorElement_eq_one_iff_mul_comm]
    have h := hcon x
    rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul] at h
    calc ⁅x, a⁆ = ⁅x, a⁆ * a * a⁻¹ := by group
      _ = a * a⁻¹ := by rw [h]
      _ = 1 := by group
  have hne : a ≠ (w : H) * a := by
    intro h
    have h1 : (w : H) = 1 := by
      have h' := congrArg (fun t => t * a⁻¹) h
      simpa [mul_assoc] using h'.symm
    exact hw1 h1
  have hclass : conjugatesOf a = {a, (w : H) * a} := by
    ext b
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := isConj_iff.mp hb
      rcases hcomm_u c with h | h
      · left; exact hc.symm.trans h
      · right; exact hc.symm.trans h
    · intro hb
      rcases hb with rfl | rfl
      · exact mem_conjugatesOf_self
      · obtain ⟨c, hc⟩ := hnc
        rcases hcomm_u c with h | h
        · exact absurd h hc
        · exact isConj_iff.mpr ⟨c, h⟩
  have hindex : (Subgroup.centralizer ({a} : Set H)).index = 2 := by
    rw [Subgroup.index_centralizer_eq_ncard, hclass, Set.ncard_pair hne]
  have hmain := Subgroup.card_mul_index (Subgroup.centralizer ({a} : Set H))
  rw [hindex, hcard] at hmain
  omega

open Subgroup in
theorem card_centralizer_of_mulEquiv {G G' : Type*} [Group G] [Group G'] {P : Subgroup G'}
    (e : G ≃* P) (x : G) :
    Nat.card (centralizer {x}) = Nat.card (centralizer {(e x : G')} ⊓ P : Subgroup G') := by
  have hι : Function.Injective (P.subtype.comp e.toMonoidHom) :=
    Subtype.val_injective.comp e.injective
  have hmap : (centralizer {x}).map (P.subtype.comp e.toMonoidHom) =
      centralizer {(e x : G')} ⊓ P := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z * x = x * z := mem_centralizer_singleton_iff.mp hz
      refine mem_inf.2 ⟨?_, (e z).2⟩
      rw [mem_centralizer_singleton_iff]
      change ((e z : P) : G') * (e x : P) = (e x : P) * (e z : P)
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul, hz']
    · intro hw
      obtain ⟨hwc, hwP⟩ := mem_inf.1 hw
      rw [mem_centralizer_singleton_iff] at hwc
      refine ⟨e.symm ⟨w, hwP⟩, mem_centralizer_singleton_iff.mpr ?_, ?_⟩
      · apply e.injective
        apply Subtype.ext
        rw [map_mul, map_mul, MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_mul]
        exact hwc
      · change ((e (e.symm ⟨w, hwP⟩) : P) : G') = w
        rw [MulEquiv.apply_symm_apply]
  rw [← hmap, Subgroup.card_map_of_injective hι]

theorem card_commutator_congr
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (commutator G) = Nat.card (commutator H) := by
  have hm : (commutator G).map e.toMonoidHom = commutator H := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective]
    rfl
  rw [← hm,Subgroup.card_map_of_injective e.injective]

theorem card_commutator_dvd_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) : Nat.card (commutator G) ∣ Nat.card (commutator H) := by
  have h1 : (commutator G).map f ≤ commutator H := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have h2 := Subgroup.card_dvd_of_le h1
  rwa [Subgroup.card_map_of_injective hf] at h2

theorem card_eq_card_map_mk'_mul_card {H : Type*} [Group H] {X N : Subgroup H} [N.Normal]
    (hNX : N ≤ X) :
    Nat.card X = Nat.card (X.map (QuotientGroup.mk' N)) * Nat.card N := by
  have h := Subgroup.relIndex_mul_card (H := (QuotientGroup.mk' N).ker) (K := X)
  rw [Subgroup.relIndex_ker, QuotientGroup.ker_mk', inf_of_le_left hNX] at h
  exact h.symm

theorem card_eq_mul_card_map_mk {P : Type*} [Group P] [Finite P] (Z T : Subgroup P) [Z.Normal]
    (hZT : Z ≤ T) :
    Nat.card T = Nat.card Z * Nat.card (T.map (QuotientGroup.mk' Z)) := by
  have hker : (QuotientGroup.mk' Z).ker = Z := QuotientGroup.ker_mk' Z
  have hidx : (T.map (QuotientGroup.mk' Z)).index = T.index :=
    Subgroup.index_map_eq T (QuotientGroup.mk'_surjective Z) (by rw [hker]; exact hZT)
  have h1 := Subgroup.card_mul_index T
  have h2 := Subgroup.card_mul_index (T.map (QuotientGroup.mk' Z))
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  have hpos : 0 < T.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [hidx] at h2
  have : Nat.card T * T.index = (Nat.card Z * Nat.card (T.map (QuotientGroup.mk' Z))) * T.index := by
    calc Nat.card T * T.index = Nat.card P := h1
      _ = Nat.card (P ⧸ Z) * Nat.card Z := h3
      _ = (Nat.card Z * Nat.card (T.map (QuotientGroup.mk' Z))) * T.index := by
          rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

theorem card_eq_mul_center {K : Type} [Group K] (X : Subgroup K) :
    Nat.card X = Nat.card (X ⧸ Subgroup.center X) * Nat.card (Subgroup.center X) :=
  Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X)

theorem card_map_mk_mul_card_inf {X : Type*} [Group X] (N H : Subgroup X) [N.Normal] :
    Nat.card (H.map (QuotientGroup.mk' N)) * Nat.card ↥(N ⊓ H) = Nat.card H := by
  have h1 := Subgroup.relIndex_ker (K := H) (QuotientGroup.mk' N)
  have h2 := Subgroup.relIndex_mul_card (H := (QuotientGroup.mk' N).ker) (K := H)
  rw [QuotientGroup.ker_mk'] at h1 h2
  rw [← h1]
  exact h2

theorem card_map_quotient_of_inf_eq_bot {Q : Type} [Group Q] (N : Subgroup Q)
    [N.Normal] (A : Subgroup Q) (h : A ⊓ N = ⊥) :
    Nat.card (A.map (QuotientGroup.mk' N)) = Nat.card A := by
  let f : ↥A →* Q ⧸ N := (QuotientGroup.mk' N).comp A.subtype
  have hrange : f.range = A.map (QuotientGroup.mk' N) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact Subgroup.mem_map_of_mem _ a.2
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hker : f.ker = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxN : (x : Q) ∈ N := by
        have hx1 : f x = 1 := hx
        exact (QuotientGroup.eq_one_iff (x : Q)).mp hx1
      have hxA : (x : Q) ∈ A ⊓ N := ⟨x.2, hxN⟩
      rw [h] at hxA
      exact Subtype.ext (Subgroup.mem_bot.mp hxA)
    · intro hx
      rw [Subgroup.mem_bot] at hx
      rw [hx]
      exact map_one f
  have hcard := Subgroup.card_ker_mul_card_range f
  rw [hker, hrange, Subgroup.card_bot, one_mul] at hcard
  exact hcard

theorem card_stabilizer_frame_eq_card_centralizer {V : Type} [Group V] {L' : Type} [Group L']
    {A : Subgroup (MulAut L')} {σ : V →* L'} (Θ : V ≃* ↥A)
    (hΘ : ∀ f, ((Θ f : ↥A) : MulAut L') = MulAut.conj (σ f)) (J : Subgroup L') :
    Nat.card ↥(A ⊓ ⨅ j : J, MulAction.stabilizer (MulAut L') (j : L')) =
      Nat.card {f : V // ∀ j ∈ J, σ f * j = j * σ f} := by
  classical
  refine Nat.card_congr ?_
  let toF : ↥(A ⊓ ⨅ j : J, MulAction.stabilizer (MulAut L') (j : L')) →
      {f : V // ∀ j ∈ J, σ f * j = j * σ f} := fun b =>
    let f : V := Θ.symm ⟨(b : MulAut L'), (Subgroup.mem_inf.mp b.2).1⟩
    ⟨f, by
      intro j hj
      have hbj : (b : MulAut L') j = j := by
        have h := MulAction.mem_stabilizer_iff.mp
          (Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp b.2).2 ⟨j, hj⟩)
        simpa [MulAut.smul_def] using h
      have hbf : (b : MulAut L') = MulAut.conj (σ f) := by
        have hfA : Θ f = (⟨(b : MulAut L'), (Subgroup.mem_inf.mp b.2).1⟩ : ↥A) :=
          MulEquiv.apply_symm_apply Θ _
        rw [← hΘ f]
        exact (congrArg Subtype.val hfA).symm
      rw [hbf, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hbj
      exact hbj⟩
  let toG : {f : V // ∀ j ∈ J, σ f * j = j * σ f} →
      ↥(A ⊓ ⨅ j : J, MulAction.stabilizer (MulAut L') (j : L')) :=
    fun c => ⟨((Θ c.1 : ↥A) : MulAut L'), by
      refine Subgroup.mem_inf.mpr ⟨(Θ c.1).2, ?_⟩
      rw [Subgroup.mem_iInf]
      intro j
      rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, hΘ, MulAut.conj_apply]
      have hcomm := c.2 j j.2
      rw [hcomm]
      group⟩
  refine ⟨toF, toG, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    simp only [toF, toG]
    rw [MulEquiv.apply_symm_apply]
  · intro c
    apply Subtype.ext
    simp only [toF, toG]
    rw [MulEquiv.symm_apply_eq]

open scoped Pointwise in
theorem card_sup_zpowers_of_sq_mem {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    {g : G} (hn : g ∈ Subgroup.normalizer (N : Set G)) (hsq : g * g ∈ N) (hg : g ∉ N) :
    Nat.card ↥(N ⊔ Subgroup.zpowers g) = 2 * Nat.card ↥N := by
  set M := N ⊔ Subgroup.zpowers g with hM
  have hgM : g ∈ M := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  have hmul : (↑M : Set G) = (N : Set G) * (Subgroup.zpowers g : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left N _ (Subgroup.zpowers_le.mpr hn)
  have hsq' : g ^ 2 ∈ N := by simpa [sq] using hsq
  have key : ∀ x ∈ M, x ∈ N ∨ x * g ∈ N := by
    intro x hx
    rw [← SetLike.mem_coe, hmul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    beta_reduce
    have hk : g ^ k = (g ^ 2) ^ (k / 2) * g ^ (k % 2) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      omega
    have hN2 : (g ^ 2) ^ (k / 2) ∈ N := Subgroup.zpow_mem _ hsq' _
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left
      rw [hk, h0, zpow_zero, mul_one]
      exact N.mul_mem ha hN2
    · right
      have : a * g ^ k * g = a * (g ^ 2) ^ (k / 2) * g ^ 2 := by
        rw [hk, h1, zpow_one]
        simp only [sq, mul_assoc]
      rw [this]
      exact N.mul_mem (N.mul_mem ha hN2) hsq'
  have h2 : N.relIndex M = 2 := by
    rw [Subgroup.relIndex_eq_two_iff]
    refine ⟨g, hgM, fun b hb => ?_⟩
    rcases key b hb with h | h
    · right
      exact ⟨h, fun hbg => hg (by simpa using N.mul_mem (N.inv_mem h) hbg)⟩
    · left
      exact ⟨h, fun hbN => hg (by simpa using N.mul_mem (N.inv_mem hbN) h)⟩
  have h3 := Subgroup.relIndex_mul_card N M
  rw [inf_eq_left.mpr le_sup_left, h2] at h3
  exact h3.symm

theorem card_zpowers_sup_zpowers_of_order_three {G : Type*} [Group G] [Finite G] {Z V : G}
    (hZV : Z * V = V * Z) (hZ3 : Z ^ 3 = 1) (hZ1 : Z ≠ 1) (hV3 : V ^ 3 = 1)
    (hVZ : V ∉ Subgroup.zpowers Z) :
    Nat.card (Subgroup.zpowers Z ⊔ Subgroup.zpowers V : Subgroup G) = 9 := by
  have hV1 : V ≠ 1 := fun h => hVZ (h ▸ Subgroup.one_mem _)
  have hZo : orderOf Z = 3 := orderOf_eq_prime hZ3 hZ1
  have hVo : orderOf V = 3 := orderOf_eq_prime hV3 hV1
  have hinf : Subgroup.zpowers Z ⊓ Subgroup.zpowers V = ⊥ := by
    have hd : Nat.card (Subgroup.zpowers Z ⊓ Subgroup.zpowers V : Subgroup G) ∣ 3 := by
      rw [← hVo, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact Subgroup.card_eq_one.1 h
    · exfalso
      have heq : Subgroup.zpowers Z ⊓ Subgroup.zpowers V = Subgroup.zpowers V :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, Nat.card_zpowers, hVo])
      apply hVZ
      have hV : V ∈ Subgroup.zpowers Z ⊓ Subgroup.zpowers V := by
        rw [heq]
        exact Subgroup.mem_zpowers V
      exact hV.1
  have hc : ∀ (x : Subgroup.zpowers Z) (y : Subgroup.zpowers V),
      Commute ((Subgroup.zpowers Z).subtype x) ((Subgroup.zpowers V).subtype y) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨α, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨β, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact (show Commute Z V from hZV).zpow_zpow α β
  let μ := MonoidHom.noncommCoprod (Subgroup.zpowers Z).subtype (Subgroup.zpowers V).subtype hc
  have hμ : ∀ x, μ x = (x.1 : G) * x.2 := fun _ => rfl
  have hrange : μ.range = Subgroup.zpowers Z ⊔ Subgroup.zpowers V := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hμ]
      exact mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)
    · refine sup_le (fun g hg => ⟨(⟨g, hg⟩, 1), by rw [hμ]; simp⟩)
        (fun g hg => ⟨(1, ⟨g, hg⟩), by rw [hμ]; simp⟩)
  have hinj : Function.Injective μ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    have hxy0 : x * y = 1 := hxy
    have hxy' : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy0
    have hx1 : x = 1 := by
      have hxV : x ∈ Subgroup.zpowers V := hxy' ▸ inv_mem hy
      have hxinf : x ∈ Subgroup.zpowers Z ⊓ Subgroup.zpowers V := ⟨hx, hxV⟩
      rw [hinf] at hxinf
      exact (Subgroup.mem_bot.1 hxinf)
    have hy1 : y = 1 := by
      rw [hx1, one_mul] at hxy0
      exact hxy0
    subst hx1 hy1
    rfl
  rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod,
    Nat.card_zpowers, Nat.card_zpowers, hZo, hVo]

theorem chapter2_claim12_global_index_from_local_hall_data
    {G H A : Type*} [Group G] [Finite G] [Group H] [Group A]
    (p : ℕ) (K : Subgroup G) [K.Normal] (L : Subgroup H) [L.Normal]
    (hquot : Nonempty ((G ⧸ K) ≃* (H ⧸ L)))
    (phi : (H ⧸ L) →* A) (hphi : Function.Surjective phi)
    (hcard : Nat.card A = p) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card (G ⧸ N) = p := by
  classical
  let e : (G ⧸ K) ≃* (H ⧸ L) := Classical.choice hquot
  let psi : G →* A :=
    phi.comp (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have hpsi : Function.Surjective psi :=
    hphi.comp (e.surjective.comp (QuotientGroup.mk'_surjective K))
  refine ⟨psi.ker, inferInstance, ?_⟩
  exact
    (Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective psi hpsi).toEquiv).trans hcard

open scoped commutatorElement in
theorem commutator_le_of_card {G : Type} [Group G] [Finite G]
    {H J : Subgroup G} (hJH : J ≤ H) (hcard : Nat.card ↥H ≤ 2 * Nat.card ↥J) : ⁅H, H⁆ ≤ J := by
  set J' : Subgroup ↥H := J.subgroupOf H
  have hJ' : Nat.card ↥J' = Nat.card ↥J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJH).toEquiv
  have hidx := J'.card_mul_index
  rw [hJ'] at hidx
  have hle : J'.index ≤ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := ↥J))
    rw [hidx]
    linarith
  have hne : J'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [Subgroup.commutator_le]
  intro g₁ h₁ g₂ h₂
  set a : ↥H := ⟨g₁, h₁⟩
  set b : ↥H := ⟨g₂, h₂⟩
  have key : ⁅a, b⁆ ∈ J' := by
    obtain hI | hI : J'.index = 1 ∨ J'.index = 2 := by omega
    · rw [Subgroup.index_eq_one.1 hI]
      exact Subgroup.mem_top _
    · have h2 : ∀ c d : ↥H, c * d ∈ J' ↔ (c ∈ J' ↔ d ∈ J') := fun c d =>
        Subgroup.mul_mem_iff_of_index_two hI
      have hab : ⁅a, b⁆ = a * b * (a⁻¹ * b⁻¹) := by
        rw [commutatorElement_def]
        group
      rw [hab, h2, h2, h2, inv_mem_iff, inv_mem_iff]
  exact (Subgroup.mem_subgroupOf).1 key

lemma eq_of_mem_center_of_card_two {Q : Type*} [Group Q]
    (hcard : Nat.card (Subgroup.center Q) = 2) {u v : Q}
    (hu : u ∈ Subgroup.center Q) (hv : v ∈ Subgroup.center Q) (hu1 : u ≠ 1) (hv1 : v ≠ 1) :
    u = v := by
  obtain ⟨m, hm, huniq⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center Q)).mp hcard
  exact Subtype.ext_iff.mp ((huniq ⟨u, hu⟩ (by simpa using hu1)).trans
    (huniq ⟨v, hv⟩ (by simpa using hv1)).symm)

theorem eq_one_of_mem_center_of_pow_three {G : Type} [Group G] [Finite G]
    (hZ : ¬ 3 ∣ Nat.card (Subgroup.center G)) {z : G} (hz : z ∈ Subgroup.center G)
    (h3 : z ^ 3 = 1) : z = 1 := by
  have hw : (⟨z, hz⟩ : Subgroup.center G) ^ 3 = 1 := Subtype.ext (by simpa using h3)
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hw) with h1 | h1
  · exact congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
  · have hdvd := orderOf_dvd_natCard (⟨z, hz⟩ : Subgroup.center G)
    rw [h1] at hdvd
    exact absurd hdvd hZ

theorem eq_one_of_odd_center {X : Type*} [Group X]
    (hZ : Odd (Nat.card (Subgroup.center X))) {c : X}
    (hc : c ∈ Subgroup.center X) (hc2 : c * c = 1) : c = 1 := by
  have h1 : orderOf (⟨c, hc⟩ : Subgroup.center X) ∣ Nat.card ↥(Subgroup.center X) :=
    orderOf_dvd_natCard _
  have h2 : orderOf (⟨c, hc⟩ : Subgroup.center X) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    simpa [pow_two] using hc2
  have h3 : Nat.gcd 2 (Nat.card ↥(Subgroup.center X)) = 1 :=
    Nat.coprime_two_left.mpr hZ
  have h4 : orderOf (⟨c, hc⟩ : Subgroup.center X) = 1 :=
    Nat.dvd_one.mp (h3 ▸ Nat.dvd_gcd h2 h1)
  have := orderOf_eq_one_iff.mp h4
  exact congrArg Subtype.val this

theorem exists_sq_eq_one_mk_eq {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] (hN : Odd (Nat.card N)) (u : G ⧸ N) (hu : u ^ 2 = 1) :
    ∃ s : G, s ^ 2 = 1 ∧ (s : G ⧸ N) = u := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
  have hg2 : g ^ 2 ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hu
  refine ⟨g ^ Nat.card N, ?_, ?_⟩
  · have h1 : (⟨g ^ 2, hg2⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
    have h2 := congrArg Subtype.val h1
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at h2
    rw [← pow_mul, mul_comm, pow_mul]
    exact h2
  · obtain ⟨k, hk⟩ := hN
    rw [QuotientGroup.mk_pow, hk, pow_succ, pow_mul, hu, one_pow, one_mul]

theorem ffL_false_of_central_three {G : Type} [Group G] [Finite G] {X : Subgroup G}
    (hZ3 : ¬ 3 ∣ Nat.card (Subgroup.center ↥X)) (e : ↥X) (he : e ∈ Subgroup.center ↥X)
    (he3 : e ^ 3 = 1) (he1 : e ≠ 1) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let z : ↥(Subgroup.center ↥X) := ⟨e, he⟩
  have hz3 : z ^ 3 = 1 := Subtype.ext he3
  have hz1 : z ≠ 1 := fun h => he1 (congrArg (fun w : ↥(Subgroup.center ↥X) => (w : ↥X)) h)
  exact hZ3 ((orderOf_eq_prime hz3 hz1) ▸ orderOf_dvd_natCard z)

theorem fi23_card_inf_centralizer_eq {Q A : Type} [Group Q] [Group A] {E : Subgroup Q}
    (e : ↥E ≃* A) {y : Q} (hyE : y ∈ E) :
    Nat.card ↥(E ⊓ Subgroup.centralizer ({y} : Set Q)) =
      Nat.card ↥(Subgroup.centralizer ({e ⟨y, hyE⟩} : Set A)) := by
  have h1 : (Subgroup.centralizer ({y} : Set Q)).subgroupOf E =
      Subgroup.centralizer ({(⟨y, hyE⟩ : ↥E)} : Set ↥E) := by
    ext z
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    exact (Submonoid.commute_coe_coe (s := E) (x := z) (y := Subtype.mk y hyE))
  have h2 : Nat.card ↥(E ⊓ Subgroup.centralizer ({y} : Set Q)) =
      Nat.card ↥((Subgroup.centralizer ({y} : Set Q)).subgroupOf E) := by
    rw [← Subgroup.card_map_of_injective E.subtype_injective, Subgroup.subgroupOf_map_subtype,
      inf_comm]
  rw [h2, h1]
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun z => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  change _ ↔ e z * e ⟨y, hyE⟩ = e ⟨y, hyE⟩ * e z
  rw [← map_mul, ← map_mul]
  exact e.injective.eq_iff.symm

theorem heis_odd_card_center_of_eq_bot {L : Type} [Group L] (h : Subgroup.center L = ⊥) :
    Odd (Nat.card (Subgroup.center L)) := by
  rw [h]
  simp

theorem kdh_exp_center {L : Type} [Group L] [Finite L]
    (hZ : Nat.card (Subgroup.center L) = 3) : ∀ z ∈ Subgroup.center L, z ^ 3 = 1 := by
  intro z hz
  have h := congrArg Subtype.val (pow_card_eq_one' (G := ↥(Subgroup.center L)) (x := ⟨z, hz⟩))
  rw [hZ] at h
  simpa using h

theorem kgLangS1EExcE6EvenAux_fix_center {K : Type} [Group K] [Finite K]
    (hZ : Nat.card (Subgroup.center K) ∣ 3) (α : MulAut K) (hα : α ^ 3 = 1)
    (z : K) (hz : z ∈ Subgroup.center K) : α z = z := by
  classical
  by_cases hz1 : z = 1
  · rw [hz1, map_one]
  have hcen : α z ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    have h := hz (α.symm g)
    calc g * α z = α (α.symm g) * α z := by rw [MulEquiv.apply_symm_apply]
      _ = α (α.symm g * z) := (map_mul α _ _).symm
      _ = α (z * α.symm g) := by rw [h]
      _ = α z * α (α.symm g) := map_mul α _ _
      _ = α z * g := by rw [MulEquiv.apply_symm_apply]
  let z' : Subgroup.center K := ⟨z, hz⟩
  have hz'1 : z' ≠ 1 := fun h => hz1 (congrArg Subtype.val h)
  have hdvd : orderOf z' ∣ 3 := (orderOf_dvd_natCard z').trans hZ
  have hord : orderOf z' = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hz'1
    · exact h
  have hcard : Nat.card (Subgroup.center K) = 3 :=
    Nat.dvd_antisymm hZ (hord ▸ orderOf_dvd_natCard z')
  have hz3 : z ^ 3 = 1 := by
    have h1 : z' ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    simpa using congrArg Subtype.val h1
  have htop : Subgroup.zpowers z' = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]
  have hmem : (⟨α z, hcen⟩ : Subgroup.center K) ∈ Subgroup.zpowers z' := by
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hαz : α z = z ^ m := by simpa using (congrArg Subtype.val hm).symm
  have hordz : orderOf z = 3 :=
    (orderOf_injective (Subgroup.center K).subtype Subtype.coe_injective z').trans hord
  have hmod : α z = z ^ (m % 3) := by
    rw [hαz, ← zpow_mod_orderOf z m, hordz]
    norm_num
  have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hr with h | h | h
  · rw [h, zpow_zero] at hmod
    exact absurd (α.injective (hmod.trans (map_one α).symm)) hz1
  · rw [h, zpow_one] at hmod
    exact hmod
  · exfalso
    rw [h, zpow_two] at hmod
    have h3α : α (α (α z)) = z := by
      have h := congrArg (fun φ : MulAut K => φ z)
        (show α * (α * α) = 1 by rw [← pow_three]; exact hα)
      simpa only [MulAut.mul_apply, MulAut.one_apply] using h
    have hzz : z * z * (z * z) = z := by
      calc z * z * (z * z) = z * (z * z) * z := by simp only [mul_assoc]
        _ = z ^ 3 * z := by rw [pow_three]
        _ = z := by rw [hz3, one_mul]
    have h2α : α (α z) = z := by rw [hmod, map_mul, hmod, hzz]
    rw [h2α, hmod] at h3α
    exact hz1 (by simpa using h3α)

theorem ks12N_card_eq_three_mul {X : Type} [Group X] {Z : Subgroup X} [Z.Normal]
    (hZ3 : Nat.card Z = 3) {E : Subgroup X} (hZE : Z ≤ E) {P : Subgroup (X ⧸ Z)}
    (hP : E.map (QuotientGroup.mk' Z) = P) : Nat.card E = 3 * Nat.card P := by
  obtain ⟨f, hf⟩ : ∃ f : E →* X ⧸ Z, f = (QuotientGroup.mk' Z).comp E.subtype := ⟨_, rfl⟩
  have hrange : f.range = P := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype, hP]
  have hker_map : f.ker.map E.subtype = Z := by
    ext w
    constructor
    · intro hw
      obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hw
      have he' : ((e : X) : X ⧸ Z) = 1 := by
        have h1 := MonoidHom.mem_ker.mp he
        rw [hf] at h1
        exact h1
      exact (QuotientGroup.eq_one_iff _).mp he'
    · intro hw
      refine Subgroup.mem_map.mpr ⟨⟨w, hZE hw⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
      rw [hf]
      exact (QuotientGroup.eq_one_iff w).mpr hw
  have hker : Nat.card f.ker = 3 := by
    have h := Subgroup.card_map_of_injective (K := f.ker) (f := E.subtype)
      (Subgroup.subtype_injective E)
    rw [hker_map, hZ3] at h
    exact h.symm
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, hker, hrange] at h1
  exact h1.symm

open Subgroup in
lemma local_zpowers_inf_eq_bot_of_notMem {G : Type} [Group G] {t : G} {C : Subgroup G}
    (ht : t ∉ C) (hcard : Nat.card ↥(zpowers t) = 2) : zpowers t ⊓ C = ⊥ := by
  have : Fact (Nat.card ↥(zpowers t)).Prime := ⟨by rw [hcard]; exact Nat.prime_two⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (C.subgroupOf (zpowers t)) with h | h
  · have hd : Disjoint C (zpowers t) := Subgroup.subgroupOf_eq_bot.mp h
    rw [Subgroup.disjoint_def] at hd
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Subgroup.mem_bot]
    exact hd hx.2 hx.1
  · exact absurd ((Subgroup.subgroupOf_eq_top.mp h) (Subgroup.mem_zpowers t)) ht

theorem mem_of_pow_three_mem_of_centralizer {G : Type} [Group G] [Finite G] {H : Subgroup G}
    {g : G} (hg : g ∈ Subgroup.centralizer (H : Set G)) (hg3 : g ^ 3 ∈ H)
    (hC : ¬ 3 ∣ Nat.card ↥(Subgroup.centralizer (H : Set G))) : g ∈ H := by
  have hcop : Nat.Coprime 3 (orderOf g) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h3 =>
      hC (h3.trans (Subgroup.orderOf_dvd_natCard _ hg))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact H.pow_mem hg3 m

theorem mulAut_apply_eq_of_mem_center {Q : Type*} [Group Q]
    (hcard : Nat.card (Subgroup.center Q) = 2) (ψ : MulAut Q) {a : Q}
    (ha : a ∈ Subgroup.center Q) : ψ a = a := by
  have hψa : ψ a ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun r => by
    obtain ⟨s, rfl⟩ := ψ.surjective r
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp ha s]
  by_cases h1 : a = 1
  · rw [h1, map_one]
  · have hne : (⟨ψ a, hψa⟩ : Subgroup.center Q) ≠ 1 := fun h => h1 (ψ.injective
      ((congrArg Subtype.val h).trans (map_one ψ).symm))
    have hne' : (⟨a, ha⟩ : Subgroup.center Q) ≠ 1 := fun h => h1 (congrArg Subtype.val h)
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center Q)).1 hcard
    exact congrArg Subtype.val ((hy _ hne).trans (hy _ hne').symm)

open scoped commutatorElement in
open Subgroup in
theorem mul_self_eq_one_of_mem_center_of_card_two {K : Type} [Group K]
    (hc : Nat.card (center K) = 2) {v : K} (hv : v ∈ center K) : v * v = 1 := by
  have h1 : orderOf (⟨v, hv⟩ : center K) ∣ Nat.card (center K) := orderOf_dvd_natCard _
  rw [hc] at h1
  have h2 : (⟨v, hv⟩ : center K) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 h1
  simpa [pow_two] using congrArg Subtype.val h2

theorem oeh_centralizer_three_eq_one {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (hC3 : ¬ 3 ∣ Nat.card ↥(Subgroup.centralizer (H : Set G))) {g : G}
    (hg : g ∈ Subgroup.centralizer (H : Set G)) (hg3 : g ^ 3 = 1) : g = 1 := by
  by_contra hg1
  have hord : orderOf g = 3 := orderOf_eq_prime hg3 hg1
  exact hC3 (hord ▸ Subgroup.orderOf_dvd_natCard (Subgroup.centralizer (H : Set G)) hg)

theorem q8d8_center_two {S : Type} [Group S] (h : Nat.card (Subgroup.center S)
    = 2) :
    ∃ z : S, z ≠ 1 ∧ Subgroup.center S = Subgroup.zpowers z ∧
      ∀ w ∈ Subgroup.center S, w = 1 ∨ w = z := by
  obtain ⟨y, hy1, hyu⟩ := (Nat.card_eq_two_iff' (1 : ↥(Subgroup.center S))).mp h
  have hw : ∀ w ∈ Subgroup.center S, w = 1 ∨ w = (y : S) := by
    intro w hw
    by_cases hw1 : w = 1
    · exact Or.inl hw1
    · right
      exact congrArg Subtype.val (hyu ⟨w, hw⟩ (fun h' => hw1 (congrArg Subtype.val h')))
  refine ⟨(y : S), fun h' => hy1 (Subtype.ext h'), ?_, hw⟩
  apply le_antisymm
  · intro w hwc
    rcases hw w hwc with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · exact Subgroup.zpowers_le.mpr y.2

lemma r925_le_center_of_normal_card_two {B : Type} [Group B] (N : Subgroup B) [N.Normal]
    (hN : Nat.card N = 2) : N ≤ Subgroup.center B := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : N)).mp hN
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro b
  by_cases hn1 : n = 1
  · rw [hn1, mul_one, one_mul]
  · have hnne : (⟨n, hn⟩ : N) ≠ 1 := fun h => hn1 (Subtype.ext_iff.mp h)
    have hconj : b * n * b⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn b
    have hconjne : (⟨b * n * b⁻¹, hconj⟩ : N) ≠ 1 := by
      intro h
      have hval : b * n * b⁻¹ = 1 := congrArg Subtype.val h
      apply hn1
      have h2 := congrArg (fun x => b⁻¹ * x * b) hval
      simpa [mul_assoc] using h2
    have e1 : (⟨n, hn⟩ : N) = y := huniq _ hnne
    have e2 : (⟨b * n * b⁻¹, hconj⟩ : N) = y := huniq _ hconjne
    have hbn : b * n * b⁻¹ = n := by
      have h1 : b * n * b⁻¹ = (y : B) := Subtype.ext_iff.mp e2
      have h2 : n = (y : B) := Subtype.ext_iff.mp e1
      rw [h1, h2]
    calc b * n = (b * n * b⁻¹) * b := by group
      _ = n * b := by rw [hbn]

lemma w183K3Shape_false_of_dvd_two {J : Type} [Group J] [Finite J]
    (hodd : Odd (Nat.card ↥(Subgroup.center J))) (hZ : Nontrivial ↥(Subgroup.center J))
    (hdiv : Nat.card ↥(Subgroup.center J) ∣ 2) : False := by
  have : Nontrivial ↥(Subgroup.center J) := hZ
  have h1 : Nat.card ↥(Subgroup.center J) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
    · exact h1
    · rw [h2] at hodd
      exact absurd hodd (by decide)
  exact (Finite.one_lt_card (α := ↥(Subgroup.center J))).ne' h1

section

open Subgroup
variable {G : Type} [Group G]

theorem dvd_card_conj {L : Subgroup G} {g x : G} {q : ℕ}
    (h : q ∣ Nat.card ↥(L ⊓ centralizer ({g⁻¹ * x * g} : Set G))) :
    q ∣ Nat.card ↥(L.map (MulAut.conj g).toMonoidHom ⊓ centralizer ({x} : Set G)) := by
  rw [← card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulEquiv.injective _)] at h
  refine h.trans (card_dvd_of_le ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, mem_inf, mem_centralizer_singleton_iff] at hy
  refine mem_inf.2 ⟨mem_map_of_mem _ hy.1, mem_centralizer_singleton_iff.2 ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  calc g * y * g⁻¹ * x = g * (y * (g⁻¹ * x * g)) * g⁻¹ := by group
    _ = g * (g⁻¹ * x * g * y) * g⁻¹ := by rw [hy.2]
    _ = x * (g * y * g⁻¹) := by group

end

section

open Subgroup
variable {G : Type} [Group G]

theorem card_zpowers_two {a : G} (ha : a ^ 2 = 1) (h1 : a ≠ 1) : Nat.card ↥(zpowers a) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime ha h1

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem card_ker_dvd_center {P Q : Subgroup H} (hPQ : P ≤ Q) {P' : Type*} [Group P']
    (π : ↥P →* P') (hπc : ∀ x ∈ π.ker, ((x : ↥P) : H) ∈ centralizer (Q : Set H)) :
    Nat.card π.ker ∣ Nat.card (center ↥Q) := by
  let κ : ↥π.ker →* ↥(center ↥Q) := MonoidHom.mk' (fun x =>
    ⟨⟨((x : ↥P) : H), hPQ x.1.2⟩, by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subtype.ext (mem_centralizer_iff.1 (hπc x x.2) g g.2)⟩) (fun x y => rfl)
  have hκ : Function.Injective κ := fun x y h => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(center ↥Q) => ((z : ↥Q) : H)) h
  exact Subgroup.card_dvd_of_injective κ hκ

end

section

open Subgroup
variable {Q : Type*} [Group Q] [Finite Q]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

lemma card_closure_le [Finite G] {b x z : G} (hb : b ^ 3 = 1) (hx : x ^ 3 = 1)
    (hbx : b * x = x * b) (hz : z ∈ Subgroup.zpowers b) :
    Nat.card (Subgroup.closure ({b, x, z} : Set G)) ≤ 9 := by
  have hle : Subgroup.closure ({b, x, z} : Set G) ≤ Subgroup.zpowers b ⊔ Subgroup.zpowers x := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_left hz
  have hnorm : Subgroup.zpowers b ≤ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro h
    have hc : ∀ h ∈ Subgroup.zpowers x, b * h * b⁻¹ = h := by
      intro h hh
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact (Commute.zpow_right (show Commute b x from hbx) k).mul_inv_cancel
    have hc' : ∀ h ∈ Subgroup.zpowers x, b⁻¹ * h * b = h := by
      intro h hh
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact (Commute.zpow_right (show Commute b x from hbx) k).inv_mul_cancel
    constructor
    · intro hh; rw [hc h hh]; exact hh
    · intro hh
      have h3 := hc' _ hh
      rw [show b⁻¹ * (b * h * b⁻¹) * b = h by group] at h3
      rw [h3]; exact hh
  have hset := Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm
  have hcb : Nat.card (Subgroup.zpowers b) ≤ 3 :=
    (Nat.card_zpowers b ▸ Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hb))
  have hcx : Nat.card (Subgroup.zpowers x) ≤ 3 :=
    (Nat.card_zpowers x ▸ Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hx))
  have hsurj : Function.Surjective
      (fun p : Subgroup.zpowers b × Subgroup.zpowers x =>
        (⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩ :
          ↥(Subgroup.zpowers b ⊔ Subgroup.zpowers x))) := by
    rintro ⟨s, hs⟩
    have hs' : s ∈ ((Subgroup.zpowers b : Set G) * (Subgroup.zpowers x : Set G)) := by
      rw [← hset]; exact hs
    obtain ⟨a, ha, d, hd, rfl⟩ := Set.mem_mul.mp hs'
    exact ⟨(⟨a, ha⟩, ⟨d, hd⟩), rfl⟩
  have h1 := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_prod] at h1
  calc Nat.card (Subgroup.closure ({b, x, z} : Set G))
      ≤ Nat.card ↥(Subgroup.zpowers b ⊔ Subgroup.zpowers x) := Subgroup.card_le_of_le hle
    _ ≤ Nat.card (Subgroup.zpowers b) * Nat.card (Subgroup.zpowers x) := h1
    _ ≤ 3 * 3 := Nat.mul_le_mul hcb hcx

end

section

open scoped commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
lemma normalizer_le_centralizer_of_card_two {Z : Subgroup H} (hZ : Nat.card Z = 2) :
    Subgroup.normalizer (Z : Set H) ≤ Subgroup.centralizer (Z : Set H) := by
  intro n hn
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  have hconj : n * z * n⁻¹ ∈ Z := (Subgroup.mem_normalizer_iff.mp hn z).mp hz
  by_cases hz1 : z = 1
  · subst hz1
    group
  · obtain ⟨t, ht_ne, ht_unique⟩ := (Nat.card_eq_two_iff' (1 : Z)).mp hZ
    have hz_eq : (⟨z, hz⟩ : Z) = t :=
      ht_unique ⟨z, hz⟩ (by simpa using hz1)
    have hconj_ne : (⟨n * z * n⁻¹, hconj⟩ : Z) ≠ 1 := by
      intro h
      have h1 : n * z * n⁻¹ = 1 := congrArg Subtype.val h
      have hz1' : z = 1 := by
        have := congrArg (fun x => n⁻¹ * x * n) h1
        simpa [mul_assoc] using this
      exact hz1 hz1'
    have hconj_eq : (⟨n * z * n⁻¹, hconj⟩ : Z) = t :=
      ht_unique ⟨n * z * n⁻¹, hconj⟩ hconj_ne
    have hconjH : n * z * n⁻¹ = z := by
      have h1 : n * z * n⁻¹ = (t : H) := congrArg Subtype.val hconj_eq
      have h2 : z = (t : H) := congrArg Subtype.val hz_eq
      exact h1.trans h2.symm
    calc
      z * n = (n * z * n⁻¹) * n := by rw [hconjH]
      _ = n * z := by group

end

section

variable {G : Type*} [Group G]

theorem card_sup_zpowers_three {H : Subgroup G} {w : G} (hw3 : w ^ 3 = 1)
    (hwH : w ∉ H) (hc : ∀ h ∈ H, h * w = w * h) :
    Nat.card ↥(H ⊔ Subgroup.zpowers w) = 3 * Nat.card H := by
  have hw1 : w ≠ 1 := fun h => hwH (h ▸ H.one_mem)
  have hord : orderOf w = 3 := orderOf_eq_prime hw3 hw1
  have hcard : Nat.card (Subgroup.zpowers w) = 3 := by rw [Nat.card_zpowers, hord]
  have hprime : (Nat.card (Subgroup.zpowers w)).Prime := hcard ▸ Nat.prime_three
  have hdisj : Disjoint H (Subgroup.zpowers w) := by
    rw [disjoint_iff]
    have : Fact (Nat.card (Subgroup.zpowers w)).Prime := ⟨hprime⟩
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card
      ((H ⊓ Subgroup.zpowers w).subgroupOf (Subgroup.zpowers w)) with hb | hb
    · refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
      have : (⟨u, hu.2⟩ : Subgroup.zpowers w) ∈
          (H ⊓ Subgroup.zpowers w).subgroupOf (Subgroup.zpowers w) := Subgroup.mem_subgroupOf.2 hu
      rw [hb, Subgroup.mem_bot] at this
      simpa using congrArg Subtype.val this
    · exfalso
      have : (⟨w, Subgroup.mem_zpowers w⟩ : Subgroup.zpowers w) ∈
          (H ⊓ Subgroup.zpowers w).subgroupOf (Subgroup.zpowers w) := by rw [hb]; trivial
      exact hwH (Subgroup.mem_subgroupOf.1 this).1
  let f : H →* G := H.subtype
  let g' : Subgroup.zpowers w →* G := (Subgroup.zpowers w).subtype
  have hcomm : ∀ (m : H) (n : Subgroup.zpowers w), Commute (f m) (g' n) := by
    intro m n
    obtain ⟨k, hk⟩ := n.2
    show (m : G) * (n : G) = (n : G) * m
    rw [← hk]
    exact ((Commute.zpow_right (hc m m.2 : (m : G) * w = w * m) k)).eq
  have hinj : Function.Injective (MonoidHom.noncommCoprod f g' hcomm) := by
    rw [MonoidHom.noncommCoprod_injective]
    refine ⟨H.subtype_injective, (Subgroup.zpowers w).subtype_injective, ?_⟩
    simpa [f, g'] using hdisj
  have hrange : (MonoidHom.noncommCoprod f g' hcomm).range = H ⊔ Subgroup.zpowers w := by
    rw [MonoidHom.noncommCoprod_range]
    simp [f, g']
  rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod, hcard,
    mul_comm]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_map_mk_mul {X H N : Subgroup G} [(N.subgroupOf X).Normal] (hH : H ≤ X) :
    Nat.card ((H.subgroupOf X).map (QuotientGroup.mk' (N.subgroupOf X))) * Nat.card ↥(H ⊓ N) =
      Nat.card H := by
  set φ := (QuotientGroup.mk' (N.subgroupOf X)).comp (H.subgroupOf X).subtype with hφ
  have hrange : φ.range = (H.subgroupOf X).map (QuotientGroup.mk' (N.subgroupOf X)) := by
    rw [hφ, MonoidHom.range_comp, Subgroup.range_subtype]
  have hφ1 : ∀ y : ↥(H.subgroupOf X), φ y = 1 ↔ ((y : ↥X) : G) ∈ N := fun y => by
    rw [hφ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    rfl
  have hker : Nat.card φ.ker = Nat.card ↥(H ⊓ N) :=
    Nat.card_congr
      { toFun := fun y => ⟨(((y : ↥(H.subgroupOf X)) : ↥X) : G), Subgroup.mem_inf.mpr
          ⟨Subgroup.mem_subgroupOf.mp (y : ↥(H.subgroupOf X)).2, (hφ1 _).mp y.2⟩⟩
        invFun := fun z => ⟨⟨⟨(z : G), hH (Subgroup.mem_inf.mp z.2).1⟩,
          Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mp z.2).1⟩,
          (hφ1 _).mpr (Subgroup.mem_inf.mp z.2).2⟩
        left_inv := fun y => rfl
        right_inv := fun z => rfl }
  have h1 := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_ker, hrange, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv] at h1
  rw [mul_comm]
  exact h1

theorem exists_zpowers_eq_of_card_three {B : Subgroup G} (hB3 : Nat.card B = 3) :
    ∃ b : G, B = Subgroup.zpowers b ∧ b ^ 3 = 1 ∧ b ≠ 1 := by
  classical
  have hBne : B ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hB3
    exact absurd hB3 (by norm_num)
  obtain ⟨bB, hbB1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hBne
  have hb1 : (bB : G) ≠ 1 := fun h => hbB1 (Subtype.ext h)
  have hb3 : (bB : G) ^ 3 = 1 := by
    have h := pow_card_eq_one' (G := ↥B) (x := bB)
    rw [hB3] at h
    have := congrArg Subtype.val h
    simpa using this
  refine ⟨(bB : G), ?_, hb3, hb1⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr bB.2)
  rw [Nat.card_zpowers, orderOf_eq_prime hb3 hb1]
  exact hB3.le

end

section

variable {V : Type*} [CommGroup V]

theorem odd_card_zpowers_of_pow_three {x : MulAut V} (hx3 : x ^ 3 = 1) :
    Odd (Nat.card (Subgroup.zpowers x)) := by
  rw [Nat.card_zpowers]
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hx3) with h | h <;>
    rw [h] <;> decide

end

end

end CFSG

end

namespace CFSG.StandardType.GGQ2Frame.OrthPlacement

public theorem oeh_ker_three_eq_one {G R : Type} [Group G] [Finite G] {H : Subgroup G}
    [Group R] {π : ↥H →* R}
    (hC3 : ¬ 3 ∣ Nat.card ↥(Subgroup.centralizer (H : Set G)))
    (hker : π.ker ≤ Subgroup.center ↥H) {z : ↥H} (hz : z ∈ π.ker) (hz3 : z ^ 3 = 1) :
    z = 1 := by
  apply Subtype.ext
  refine oeh_centralizer_three_eq_one hC3 ?_ ?_
  · rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact congrArg Subtype.val
      (Subgroup.mem_center_iff.mp (hker hz) ⟨g, hg⟩)
  · simpa using congrArg Subtype.val hz3

end CFSG.StandardType.GGQ2Frame.OrthPlacement
