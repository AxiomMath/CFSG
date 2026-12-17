module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.CompletePartialOrder
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2
import CFSG.Shared.Mathlib.Tactic.Group_2

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Subgroup.Centralizer`

Lemmas about notions from `Mathlib.GroupTheory.Subgroup.Centralizer` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

open Subgroup in
theorem a10yK_map_conj_zpowers {G : Type*} [Group G] (y g : G) :
    (zpowers y).map (MulAut.conj g).toMonoidHom = zpowers (g * y * g⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

theorem abelian_actor_le_element_centralizer {G : Type u} [Group G]
    (plane : Subgroup G) (hcomm : IsMulCommutative plane) (element : G) (hmem : element ∈ plane) :
    plane ≤ Subgroup.centralizer ({element} : Set G) := by
  intro other hother
  apply Subgroup.mem_centralizer_iff.mpr
  intro member hmember
  have heq : member = element := Set.mem_singleton_iff.mp hmember
  subst member
  exact congrArg (fun value : plane => (value : G))
    (isMulCommutative_iff.mp hcomm ⟨element, hmem⟩ ⟨other, hother⟩)

open scoped commutatorElement in
open Subgroup in
theorem actN_mk_coe {G : Type} [Group G] (H : Subgroup G) (g : ↥(normalizer (H : Set G)))
    (h : ↥H) : ((H.normalizerMonoidHom g h : ↥H) : G) = (g : G) * (h : G) * (g : G)⁻¹ := rfl

theorem apply_mem_centralizer {T : Type*} [Group T] {α : MulAut T} {a : T} (ha : α a = a)
    {x : T} (hx : x ∈ Subgroup.centralizer ({a} : Set T)) :
    α x ∈ Subgroup.centralizer ({a} : Set T) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  calc α x * a = α x * α a := by rw [ha]
    _ = α (x * a) := (map_mul α _ _).symm
    _ = α (a * x) := by rw [hx]
    _ = α a * α x := map_mul α _ _
    _ = a * α x := by rw [ha]

theorem burnsideF4r_cent_conj_le {M : Type} [Group M] {R : Subgroup M} {a T : M} (ha : a ∈ R)
    (h : Subgroup.centralizer ({T} : Set M) ≤ R) :
    Subgroup.centralizer ({a * T * a⁻¹} : Set M) ≤ R := by
  intro y hy
  rw [Subgroup.mem_centralizer_singleton_iff] at hy
  have h1 : a⁻¹ * y * a ∈ Subgroup.centralizer ({T} : Set M) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc a⁻¹ * y * a * T = a⁻¹ * (y * (a * T * a⁻¹)) * a := by group
      _ = a⁻¹ * ((a * T * a⁻¹) * y) * a := by rw [hy]
      _ = T * (a⁻¹ * y * a) := by group
  have h2 := h h1
  have e : y = a * (a⁻¹ * y * a) * a⁻¹ := by group
  rw [e]
  exact R.mul_mem (R.mul_mem ha h2) (R.inv_mem ha)

theorem cen_mem_iff {G : Type*} [Group G] {t u : G} :
    u ∈ Subgroup.centralizer ({t} : Set G) ↔ u * t = t * u :=
  Subgroup.mem_centralizer_singleton_iff

open Subgroup in
theorem center_eq_zpowers_of_mulEquiv {G H : Type*} [Group G] [Group H] (θ : G ≃* H) {z : G}
    (hz : center G = zpowers z) : center H = zpowers (θ z) := by
  rw [← map_center_eq θ, hz]
  exact MonoidHom.map_zpowers θ.toMonoidHom z

theorem center_map_le_centralizer {G : Type*} [Group G] (ambient : Subgroup G) :
    (Subgroup.center ambient).map ambient.subtype ≤ Subgroup.centralizer (ambient : Set G) := by
  rintro member ⟨lift, hlift, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro other hother
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hlift (⟨other, hother⟩ : ambient))

theorem centralizer_closure_pair_eq_inf {G : Type*} [Group G] (x z : G) :
    Subgroup.centralizer (Subgroup.closure ({x, z} : Set G)) =
      Subgroup.centralizer ({x} : Set G) ⊓ Subgroup.centralizer ({z} : Set G) := by
  rw [Subgroup.centralizer_closure]
  ext w
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

theorem centralizer_eq_map_center {G : Type*} [Group G] {Q : Subgroup G}
    (h : Subgroup.centralizer (Q : Set G) ≤ Q) :
    Subgroup.centralizer (Q : Set G) = (Subgroup.center Q).map Q.subtype := by
  ext g
  constructor
  · intro hg
    refine ⟨⟨g, h hg⟩, Subgroup.mem_center_iff.2 fun q => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.1 hg q q.2
  · rintro ⟨q, hq, rfl⟩
    exact Subgroup.mem_centralizer_iff.2 fun y hy =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hq ⟨y, hy⟩)

open Subgroup in
theorem centralizer_eq_of_zpowers_eq {G : Type*} [Group G] {a b : G}
    (h : zpowers a = zpowers b) : centralizer ({a} : Set G) = centralizer ({b} : Set G) := by
  rw [← centralizer_closure, ← centralizer_closure ({b} : Set G), ← zpowers_eq_closure,
    ← zpowers_eq_closure, h]

theorem centralizer_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (x : A) :
    Nonempty (↥(Subgroup.centralizer ({x} : Set A)) ≃*
      ↥(Subgroup.centralizer ({e x} : Set B))) := by
  refine ⟨{ toFun := fun u => ⟨e (u : A), ?_⟩
            invFun := fun v => ⟨e.symm (v : B), ?_⟩
            left_inv := fun u => Subtype.ext (e.symm_apply_apply (u : A))
            right_inv := fun v => Subtype.ext (e.apply_symm_apply (v : B))
            map_mul' := fun u v => Subtype.ext (map_mul e (u : A) (v : A)) }⟩
  · have hu := Subgroup.mem_centralizer_singleton_iff.1 u.2
    exact Subgroup.mem_centralizer_singleton_iff.2 (hu.map e)
  · have hv := Subgroup.mem_centralizer_singleton_iff.1 v.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    simpa using hv.map e.symm

open Subgroup in
theorem centralizer_inf_mul_eq {G : Type*} [Group G] (z a : G) :
    centralizer ({z} : Set G) ⊓ centralizer {z * a} = centralizer {z} ⊓ centralizer {a} := by
  ext x
  simp only [mem_inf, mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    calc x * a = z⁻¹ * (z * x) * a := by group
      _ = z⁻¹ * (x * z) * a := by rw [h1]
      _ = z⁻¹ * (x * (z * a)) := by group
      _ = z⁻¹ * (z * a * x) := by rw [h2]
      _ = a * x := by group
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    calc x * (z * a) = x * z * a := by group
      _ = z * x * a := by rw [h1]
      _ = z * (x * a) := by group
      _ = z * (a * x) := by rw [h2]
      _ = z * a * x := by group

theorem centralizer_inf_range_eq_map {H G : Type*} [Group H] [Group G] {f : H →* G}
    (hf : Function.Injective f) (x : H) :
    Subgroup.centralizer ({f x} : Set G) ⊓ f.range =
      (Subgroup.centralizer ({x} : Set H)).map f := by
  ext g
  constructor
  · rintro ⟨hg, ⟨y, rfl⟩⟩
    refine ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr (hf ?_), rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_singleton_iff.mp hg
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp hy).map f), ⟨y, rfl⟩⟩

theorem centralizer_le_normalizer_self {G : Type} [Group G] (K : Subgroup G) :
    Subgroup.centralizer (K : Set G) ≤ Subgroup.normalizer (K : Set G) :=
  Subgroup.centralizer_le_normalizer _

open scoped commutatorElement in
open Subgroup in
theorem centralizer_le_normalizer_set {X : Type*} [Group X] (A : Subgroup X) :
    centralizer (A : Set X) ≤ normalizer (A : Set X) := by
  intro g hg
  rw [mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    have h1 := mem_centralizer_iff.1 hg a ha
    have e : g * a * g⁻¹ = a := by rw [← h1]; group
    rw [e]; exact ha
  · intro ha
    have h1 := mem_centralizer_iff.1 hg _ ha
    have e : a = g * a * g⁻¹ := by
      calc a = g⁻¹ * ((g * a * g⁻¹) * g) := by group
        _ = g⁻¹ * (g * (g * a * g⁻¹)) := by rw [h1]
        _ = g * a * g⁻¹ := by group
    rw [e]; exact ha

open scoped commutatorElement in
open Subgroup in
theorem centralizer_mulEquiv_apply {G : Type*} [Group G] (θ : G ≃* G) (μ : G) :
    centralizer {θ μ} = (centralizer {μ}).map θ.toMonoidHom := by
  ext x
  simp only [mem_centralizer_singleton_iff, mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · intro hx
    refine ⟨θ.symm x, ?_, θ.apply_symm_apply x⟩
    apply θ.injective
    rw [map_mul, map_mul, θ.apply_symm_apply, hx]
  · rintro ⟨y, hy, rfl⟩
    exact Commute.map hy θ

theorem centralizer_one_eq_top {X : Type*} [Group X] :
    Subgroup.centralizer ({1} : Set X) = ⊤ :=
  eq_top_iff.2 fun g _ => Subgroup.mem_centralizer_singleton_iff.2 (by simp)

theorem centralizer_pair {G : Type*} [Group G] (a b : G) :
    Subgroup.centralizer ({a, b} : Set G) =
      Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b} := by
  ext x
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_inf, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

theorem centralizer_pow_eq_of_pow_three {P : Type*} [Group P] {c : P} (hc : c ^ 3 = 1) {e : ℕ}
    (he : e = 1 ∨ e = 2) :
    Subgroup.centralizer ({c ^ e} : Set P) = Subgroup.centralizer ({c} : Set P) := by
  rcases he with rfl | rfl
  · rw [pow_one]
  · ext x
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hx
      have hc4 : c = c ^ 2 * c ^ 2 := by
        rw [← pow_add, show 2 + 2 = 3 + 1 by norm_num, pow_add, hc, one_mul, pow_one]
      calc x * c = x * (c ^ 2 * c ^ 2) := by rw [← hc4]
        _ = c ^ 2 * c ^ 2 * x := by
          rw [← mul_assoc, hx, mul_assoc, hx, mul_assoc]
        _ = c * x := by rw [← hc4]
    · intro hx
      simpa [pow_two] using hx.mul_right hx

theorem centralizer_singleton_conj {K : Type*} [Group K] (g t : K) :
    Subgroup.centralizer ({(MulAut.conj g).toMonoidHom t} : Set K) =
      (Subgroup.centralizer ({t} : Set K)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx]
      _ = t * (g⁻¹ * x * g) := by group
  · intro hx
    calc x * (g * t * g⁻¹) = g * ((g⁻¹ * x * g) * t) * g⁻¹ := by group
      _ = g * (t * (g⁻¹ * x * g)) * g⁻¹ := by rw [hx]
      _ = g * t * g⁻¹ * x := by group

open Subgroup in
theorem centralizer_singleton_eq_centralizer_zpowers {G : Type*} [Group G] (w : G) :
    centralizer ({w} : Set G) = centralizer ((zpowers w : Subgroup G) : Set G) := by
  rw [zpowers_eq_closure, centralizer_closure]

theorem centralizer_singleton_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a : G) :
    Subgroup.centralizer ({e a} : Set H) =
      (Subgroup.centralizer ({a} : Set G)).map e.toMonoidHom := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨e.symm g, ?_, by simp⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Commute.of_map e.injective (by simpa using h)
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    simpa using hx.map e

theorem centralizer_sq_eq {G : Type*} [Group G] {x : G} (hx : x ^ 3 = 1) :
    Subgroup.centralizer ({x ^ 2} : Set G) = Subgroup.centralizer {x} := by
  ext y
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  have hx4 : (x ^ 2) ^ 2 = x := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hx, one_mul]
  constructor
  · intro h
    have h2 : Commute y ((x ^ 2) ^ 2) := (Commute.pow_right (Commute.symm (Commute.symm h)) 2)
    rw [hx4] at h2
    exact h2.eq
  · intro h
    exact (Commute.pow_right h 2).eq

theorem centralizer_subgroupOf_iff {G : Type*} [Group G]
    (subgroup overgroup : Subgroup G) (hsubgroup : subgroup ≤ overgroup) (element : overgroup) :
    element ∈ Subgroup.centralizer (subgroup.subgroupOf overgroup : Set overgroup) ↔
      element.val ∈ Subgroup.centralizer (subgroup : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hcentral factor hfactor
    have hequal := hcentral ⟨factor, hsubgroup hfactor⟩ hfactor
    exact congrArg Subtype.val hequal
  · intro hcentral factor hfactor
    exact Subtype.ext (hcentral factor.val hfactor)

theorem centralizer_subgroupOf_normal {G : Type*} [Group G] {X V : Subgroup G}
    (hVn : ∀ x ∈ X, ∀ v ∈ V, x * v * x⁻¹ ∈ V) :
    ((Subgroup.centralizer (V : Set G)).subgroupOf X).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hn ⊢
  intro v hv
  have hv' : (g : G)⁻¹ * v * ((g : G)⁻¹)⁻¹ ∈ V := hVn _ (X.inv_mem g.2) v hv
  have h := hn _ hv'
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc v * ((g : G) * (n : G) * (g : G)⁻¹)
      = (g : G) * (((g : G)⁻¹ * v * ((g : G)⁻¹)⁻¹) * (n : G)) * (g : G)⁻¹ := by group
    _ = (g : G) * ((n : G) * ((g : G)⁻¹ * v * ((g : G)⁻¹)⁻¹)) * (g : G)⁻¹ := by rw [h]
    _ = (g : G) * (n : G) * (g : G)⁻¹ * v := by group

open Subgroup in
theorem centralizer_subgroupOf_singleton {Y : Type*} [Group Y] (X : Subgroup Y) (x : X) :
    centralizer ({x} : Set X) = (centralizer ({(x : Y)} : Set Y)).subgroupOf X := by
  ext y
  rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem centralizer_transport {G : Type*} [Group G]
    (automorphism : G ≃* G) (factor : Subgroup G) (member : G) :
    automorphism member ∈ Subgroup.centralizer (factor.map automorphism.toMonoidHom : Set G) ↔
      member ∈ Subgroup.centralizer (factor : Set G) := by
  constructor
  · intro hcentral
    apply Subgroup.mem_centralizer_iff.mpr
    intro other hother
    apply automorphism.injective
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hcentral (automorphism other) (Subgroup.mem_map.mpr ⟨other, hother, rfl⟩)
  · intro hcentral
    apply Subgroup.mem_centralizer_iff.mpr
    rintro other ⟨lift, hlift, rfl⟩
    change automorphism lift * automorphism member = automorphism member * automorphism lift
    rw [← map_mul, ← map_mul]
    exact congrArg automorphism (Subgroup.mem_centralizer_iff.mp hcentral lift hlift)

theorem centralizer_zpowers_om {G : Type*} [Group G] (t : G) :
    Subgroup.centralizer (Subgroup.zpowers t : Set G) = Subgroup.centralizer ({t} : Set G) := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

theorem closure_le_centralizer_closure {G : Type*} [Group G] {s t : Set G}
    (h : ∀ a ∈ s, ∀ b ∈ t, a * b = b * a) :
    Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure t : Set G) := by
  rw [Subgroup.closure_le]
  intro a ha
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro b hb
  induction hb using Subgroup.closure_induction with
  | mem b hb => exact (h a ha b hb).symm
  | one => rw [one_mul, mul_one]
  | mul b c _ _ hb hc => rw [mul_assoc, hc, ← mul_assoc, hb, mul_assoc]
  | inv b _ hb => exact (Commute.inv_left (show Commute b a from hb)).eq

open scoped commutatorElement in
theorem comm_central_mul_left {X : Type*} [Group X] {z x y : X}
    (hz : z ∈ Subgroup.center X) : ⁅z * x, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have h := Subgroup.mem_center_iff.mp hz (x * y * x⁻¹)
  calc z * x * y * (x⁻¹ * z⁻¹) * y⁻¹ = z * (x * y * x⁻¹) * z⁻¹ * y⁻¹ := by group
    _ = (x * y * x⁻¹) * z * z⁻¹ * y⁻¹ := by rw [← h]
    _ = x * y * x⁻¹ * y⁻¹ := by group

open scoped commutatorElement in
theorem comm_eq_one_symm {G : Type*} [Group G] {x y : G} (h : ⁅x, y⁆ = 1) : ⁅y, x⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.2 (commutatorElement_eq_one_iff_commute.1 h).symm

open scoped commutatorElement in
theorem comm_inv_right {M : Type*} [Group M] {a b : M}
    (h : ⁅a, b⁆ * b = b * ⁅a, b⁆) : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  have h1 : b⁻¹ * ⁅a, b⁆ * b = ⁅a, b⁆ := by
    rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
  have h2 : b⁻¹ * ⁅a, b⁆⁻¹ * b = ⁅a, b⁆⁻¹ := by
    calc b⁻¹ * ⁅a, b⁆⁻¹ * b = (b⁻¹ * ⁅a, b⁆ * b)⁻¹ := by group
      _ = ⁅a, b⁆⁻¹ := by rw [h1]
  rw [← h2, commutatorElement_def, commutatorElement_def]
  group

open scoped commutatorElement in
theorem comm_mul_central {K : Type*} [Group K] (a b : K) {z₁ z₂ : K}
    (h₁ : z₁ ∈ Subgroup.center K) (h₂ : z₂ ∈ Subgroup.center K) :
    ⁅a * z₁, b * z₂⁆ = ⁅a, b⁆ := by
  have e1 : ∀ c : K, ⁅z₁, c⁆ = 1 := fun c =>
    commutatorElement_eq_one_iff_commute.2 (Subgroup.mem_center_iff.1 h₁ c).symm
  have e2 : ∀ c : K, ⁅c, z₂⁆ = 1 := fun c =>
    commutatorElement_eq_one_iff_commute.2 (Subgroup.mem_center_iff.1 h₂ c)
  rw [commutatorElement_mul_left_eq_conj_mul, e1, commutatorElement_mul_right_eq_mul_conj, e2]
  group

theorem comm_of_le_centralizer_singleton {G : Type} [Group G] {E : Subgroup G} {x : G}
    (h : E ≤ Subgroup.centralizer {x}) : ∀ a ∈ E, a * x = x * a :=
  fun _ ha => Subgroup.mem_centralizer_singleton_iff.mp (h ha)

theorem comm_of_mem_centralizer {G : Type*} [Group G] {t u : G} (h : u ∈ Subgroup.centralizer ({t} : Set G)) :
    u * t = t * u := Subgroup.mem_centralizer_singleton_iff.1 h

open scoped commutatorElement in
open Equiv Equiv.Perm in
theorem comm_three_cycles {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ⁅swap a b * swap b c, swap a b * swap b d⁆ = swap a b * swap c d := by
  ext p
  simp only [commutatorElement_def, Perm.mul_apply, swap_inv, mul_inv_rev, swap_apply_def]
  grind

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_center_mul {H : Type} [Group H] {c d x y : H}
    (hc : c ∈ Subgroup.center H) (hd : d ∈ Subgroup.center H) : ⁅c * x, d * y⁆ = ⁅x, y⁆ := by
  have h1 : ∀ g : H, c * g * c⁻¹ = g := fun g => by
    rw [← Subgroup.mem_center_iff.1 hc g, mul_inv_cancel_right]
  have h2 : ∀ g : H, d * g * d⁻¹ = g := fun g => by
    rw [← Subgroup.mem_center_iff.1 hd g, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc c * x * (d * y) * (c * x)⁻¹ * (d * y)⁻¹
      = c * (x * d * y * x⁻¹) * c⁻¹ * (y⁻¹ * d⁻¹) := by group
    _ = x * d * y * x⁻¹ * (y⁻¹ * d⁻¹) := by rw [h1]
    _ = x * (d * (y * x⁻¹ * y⁻¹) * d⁻¹) := by group
    _ = x * (y * x⁻¹ * y⁻¹) := by rw [h2]
    _ = x * y * x⁻¹ * y⁻¹ := by group

open scoped commutatorElement in
theorem commutatorElement_central_left {G : Type} [Group G] {z p q : G}
    (hz : z ∈ Subgroup.center G) : ⁅z * p, q⁆ = ⁅p, q⁆ := by
  have hX : ∀ X : G, z * X * z⁻¹ = X := fun X => by
    rw [← Subgroup.mem_center_iff.mp hz X]
    simp
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have e : z * p * q * (p⁻¹ * z⁻¹) = z * (p * q * p⁻¹) * z⁻¹ := by group
  rw [e, hX]

open scoped commutatorElement in
theorem commutatorElement_central_right {G : Type} [Group G] {z p q : G}
    (hz : z ∈ Subgroup.center G) : ⁅p, z * q⁆ = ⁅p, q⁆ := by
  have hX : ∀ X : G, z * X * z⁻¹ = X := fun X => by
    rw [← Subgroup.mem_center_iff.mp hz X]
    simp
  have hpz : p * z = z * p := Subgroup.mem_center_iff.mp hz p
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have e : p * (z * q) * p⁻¹ * (q⁻¹ * z⁻¹) = z * (p * q * p⁻¹ * q⁻¹) * z⁻¹ := by
    calc p * (z * q) * p⁻¹ * (q⁻¹ * z⁻¹) = (p * z) * q * p⁻¹ * (q⁻¹ * z⁻¹) := by group
      _ = (z * p) * q * p⁻¹ * (q⁻¹ * z⁻¹) := by rw [hpz]
      _ = z * (p * q * p⁻¹ * q⁻¹) * z⁻¹ := by group
  rw [e, hX]

open scoped commutatorElement in
theorem commutatorElement_eq_mul_squares {G : Type*} [Group G] (a b : G) :
    ⁅a, b⁆ = (a * b) * (a * b) * ((b⁻¹ * a⁻¹ * b) * (b⁻¹ * a⁻¹ * b)) * (b⁻¹ * b⁻¹) := by
  rw [commutatorElement_def]; group

open scoped commutatorElement in
theorem commutatorElement_inv_left_of_central {P : Type*} [Group P] {x y : P}
    (hz : ∀ k : P, ⁅x, y⁆ * k = k * ⁅x, y⁆) : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  have e : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x := by
    rw [commutatorElement_def, commutatorElement_def]; group
  have hz' : ⁅x, y⁆⁻¹ * x = x * ⁅x, y⁆⁻¹ := by
    have := hz x⁻¹
    have h2 : (⁅x, y⁆ * x⁻¹)⁻¹ = (x⁻¹ * ⁅x, y⁆)⁻¹ := by rw [this]
    simpa [mul_inv_rev] using h2.symm
  rw [e, mul_assoc, hz', ← mul_assoc, inv_mul_cancel, one_mul]

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_mul_ch615 {G : Type*} [Group G] {M N : Subgroup G}
    (hMN : ∀ m ∈ M, ∀ n ∈ N, m * n = n * m) {a a' b b' : G} (ha : a ∈ M) (ha' : a' ∈ M)
    (hb : b ∈ N) (hb' : b' ∈ N) : ⁅a * b, a' * b'⁆ = ⁅a, a'⁆ * ⁅b, b'⁆ := by
  set φ := MonoidHom.noncommCoprod M.subtype N.subtype
    (fun m n => (hMN m m.2 n n.2 : Commute (m : G) n)) with hφ
  have h1 : φ ⁅((⟨a, ha⟩ : M), (⟨b, hb⟩ : N)), ((⟨a', ha'⟩ : M), (⟨b', hb'⟩ : N))⁆ =
      ⁅a * b, a' * b'⁆ := by
    rw [map_commutatorElement]
    rfl
  have h2 : ⁅((⟨a, ha⟩ : M), (⟨b, hb⟩ : N)), ((⟨a', ha'⟩ : M), (⟨b', hb'⟩ : N))⁆ =
      (⁅(⟨a, ha⟩ : M), ⟨a', ha'⟩⁆, ⁅(⟨b, hb⟩ : N), ⟨b', hb'⟩⁆) := by
    refine Prod.ext ?_ ?_
    · exact map_commutatorElement (MonoidHom.fst M N) _ _
    · exact map_commutatorElement (MonoidHom.snd M N) _ _
  rw [← h1, h2]
  rfl

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_mul_eq_of_conj {G : Type*} [Group G] {A B₁ B₂ z₁ z₂ : G}
    (hz₁ : z₁ ∈ center G) (hz₂ : z₂ ∈ center G) (h₁ : B₁ * A * B₁⁻¹ = z₁ * A)
    (h₂ : B₂ * A * B₂⁻¹ = z₂ * A) : ⁅B₁, B₂⁆ * A = A * ⁅B₁, B₂⁆ := by
  have hc : ∀ (g : G) {z : G}, z ∈ center G → MulAut.conj g z = z := by
    intro g z hz
    rw [MulAut.conj_apply, mem_center_iff.1 hz g, mul_inv_cancel_right]
  have hinv : ∀ {B z : G}, z ∈ center G → B * A * B⁻¹ = z * A → MulAut.conj B⁻¹ A = z⁻¹ * A := by
    intro B z hz h
    rw [MulAut.conj_apply, inv_inv]
    have e : A = z⁻¹ * (B * A * B⁻¹) := by rw [h, inv_mul_cancel_left]
    calc B⁻¹ * A * B = B⁻¹ * (z⁻¹ * (B * A * B⁻¹)) * B := by rw [← e]
      _ = (B⁻¹ * z⁻¹) * B * A := by group
      _ = z⁻¹ * A := by rw [mem_center_iff.1 (inv_mem hz) B⁻¹, inv_mul_cancel_right]
  have e₁ : MulAut.conj B₁ A = z₁ * A := h₁
  have e₂ : MulAut.conj B₂ A = z₂ * A := h₂
  have e₁' := hinv hz₁ h₁
  have e₂' := hinv hz₂ h₂
  have c₂ : ∀ g, MulAut.conj g z₂ = z₂ := fun g => hc g hz₂
  have c₁' : ∀ g, MulAut.conj g z₁⁻¹ = z₁⁻¹ := fun g => hc g (inv_mem hz₁)
  have c₂' : ∀ g, MulAut.conj g z₂⁻¹ = z₂⁻¹ := fun g => hc g (inv_mem hz₂)
  have key : MulAut.conj ⁅B₁, B₂⁆ A = A := by
    simp only [commutatorElement_def, map_mul, MulAut.mul_apply, e₂', e₁', e₂, e₁, c₂, c₁', c₂']
    have hzz : z₁ * z₂ = z₂ * z₁ := mem_center_iff.1 hz₂ z₁
    calc z₂⁻¹ * (z₁⁻¹ * (z₂ * (z₁ * A))) = (z₂⁻¹ * (z₁⁻¹ * z₂) * z₁) * A := by group
      _ = A := by
        rw [show z₁⁻¹ * z₂ = z₂ * z₁⁻¹ from by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hzz, mul_assoc, mul_inv_cancel, mul_one]]
        group
  calc ⁅B₁, B₂⁆ * A = MulAut.conj ⁅B₁, B₂⁆ A * ⁅B₁, B₂⁆ := by
        rw [MulAut.conj_apply, inv_mul_cancel_right]
    _ = A * ⁅B₁, B₂⁆ := by rw [key]

open scoped commutatorElement in
theorem commutatorElement_mul_of_mem_center {G : Type*} [Group G] (left right central : G)
    (hcentral : central ∈ Subgroup.center G) : ⁅left, right * central⁆ = ⁅left, right⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,
    (show Commute left central from (Subgroup.mem_center_iff.mp hcentral) left).commutator_eq]
  simp

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_mul_of_mem_center_left {G : Type*} [Group G] (a y : G) {s : G}
    (hs : s ∈ Subgroup.center G) : ⁅a * s, y⁆ = ⁅a, y⁆ := by
  have h1 : s * y = y * s := (Subgroup.mem_center_iff.mp hs y).symm
  simp only [commutatorElement_def, _root_.mul_inv_rev, mul_assoc]
  congr 1
  rw [← mul_assoc s y, h1, mul_assoc y s, mul_inv_cancel_left]

open scoped commutatorElement Pointwise in
theorem commutatorElement_mul_of_mem_center_right {X : Type*} [Group X] (a b : X) {k : X}
    (hk : k ∈ Subgroup.center X) : ⁅a, b * k⁆ = ⁅a, b⁆ := by
  have hka : k * a⁻¹ = a⁻¹ * k := (Subgroup.mem_center_iff.mp hk a⁻¹).symm
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * k) * a⁻¹ * (b * k)⁻¹ = a * b * (k * a⁻¹) * k⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * k) * k⁻¹ * b⁻¹ := by rw [hka]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutator_central_mul {G : Type} [Group G] {c c' : G}
    (hc : c ∈ Subgroup.center G) (hc' : c' ∈ Subgroup.center G) (d d' : G) :
    ⁅c * d, c' * d'⁆ = ⁅d, d'⁆ := by
  have h1 := Subgroup.mem_center_iff.1 hc
  have h2 := Subgroup.mem_center_iff.1 hc'
  have hz := Subgroup.mem_center_iff.1 (mul_mem hc hc')
  have e1 : c * d * (c' * d') = (c * c') * (d * d') := by
    rw [mul_assoc, ← mul_assoc d, h2 d]
    simp only [mul_assoc]
  have e2 : c' * d' * (c * d) = (c * c') * (d' * d) := by
    rw [mul_assoc, ← mul_assoc d', h1 d', ← h1 c']
    simp only [mul_assoc]
  have key : ∀ a b : G, ⁅a, b⁆ = a * b * (b * a)⁻¹ := fun a b => by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc (a * b)]
  rw [key, key, e1, e2, mul_inv_rev, ← mul_assoc, mul_assoc (c * c') (d * d'),
    ← hz ((d * d') * (d' * d)⁻¹), mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutator_cube_eq_one {G : Type*} [Group G] {x y : G} (hx : x ^ 3 = 1)
    (hzx : Commute ⁅x, y⁆ x) (_hzy : Commute ⁅x, y⁆ y) : ⁅x, y⁆ ^ 3 = 1 := by
  set z := ⁅x, y⁆ with hz
  have hcy : MulAut.conj x y = z * y := by
    rw [MulAut.conj_apply, hz, commutatorElement_def]
    group
  have hcz : MulAut.conj x z = z := by
    rw [MulAut.conj_apply, ← hzx.eq, mul_inv_cancel_right]
  have hpow : ∀ n : ℕ, (MulAut.conj x ^ n) y = z ^ n * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hcz, hcy, pow_succ, mul_assoc]
  have h3 := hpow 3
  rw [← map_pow, hx, map_one, MulAut.one_apply] at h3
  exact mul_eq_right.mp h3.symm

open Subgroup in
theorem commutator_mem_centralizer_of_isCyclic {X : Type*} [Group X] {R : Subgroup X}
    (hR : IsCyclic R) {g₁ g₂ : X} (h₁ : g₁ ∈ normalizer (R : Set X))
    (h₂ : g₂ ∈ normalizer (R : Set X)) :
    g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ centralizer (R : Set X) := by
  have := hR
  have hpow : ∀ g ∈ normalizer (R : Set X), ∃ m : ℤ, ∀ r ∈ R, g * r * g⁻¹ = r ^ m := by
    intro g hg
    let σ : R →* R :=
      { toFun := fun r => ⟨g * r * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg r).mp r.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    obtain ⟨m, hm⟩ := σ.map_cyclic
    refine ⟨m, fun r hr => ?_⟩
    have h := congrArg Subtype.val (hm ⟨r, hr⟩)
    simpa [σ] using h
  obtain ⟨m₁, hm₁⟩ := hpow g₁ h₁
  obtain ⟨m₂, hm₂⟩ := hpow g₂ h₂
  have hg21 : g₂ * g₁ ∈ normalizer (R : Set X) := Subgroup.mul_mem _ h₂ h₁
  have hrel : ∀ r ∈ R, (g₁ * g₂) * r * (g₁ * g₂)⁻¹ =
      (g₂ * g₁) * r * (g₂ * g₁)⁻¹ := by
    intro r hr
    calc (g₁ * g₂) * r * (g₁ * g₂)⁻¹ = g₁ * (g₂ * r * g₂⁻¹) * g₁⁻¹ := by group
      _ = g₁ * (r ^ m₂) * g₁⁻¹ := by rw [hm₂ r hr]
      _ = (r ^ m₂) ^ m₁ := hm₁ _ (R.zpow_mem hr m₂)
      _ = (r ^ m₁) ^ m₂ := by rw [← zpow_mul, ← zpow_mul, mul_comm]
      _ = (g₂ * g₁) * r * (g₂ * g₁)⁻¹ := by
            rw [← hm₂ _ (R.zpow_mem hr m₁), ← hm₁ r hr]
            group
  rw [Subgroup.mem_centralizer_iff]
  intro r hr
  have hs : (g₂ * g₁)⁻¹ * r * (g₂ * g₁) ∈ R := by
    have h := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg21) r).mp hr
    simpa using h
  have h3 : (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * r * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)⁻¹ = r := by
    calc (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * r * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)⁻¹
        = (g₁ * g₂) * ((g₂ * g₁)⁻¹ * r * (g₂ * g₁)) * (g₁ * g₂)⁻¹ := by group
      _ = (g₂ * g₁) * ((g₂ * g₁)⁻¹ * r * (g₂ * g₁)) * (g₂ * g₁)⁻¹ := hrel _ hs
      _ = r := by group
  calc r * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)
      = ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * r * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)⁻¹) *
          (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) := by rw [h3]
    _ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * r := by group

open scoped commutatorElement in
theorem commutator_mem_closure {G : Type*} [Group G] {S : Set G} {a b : G}
    (ha : a ∈ Subgroup.closure S) (hb : b ∈ Subgroup.closure S) : ⁅a, b⁆ ∈ Subgroup.closure S := by
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

open scoped commutatorElement in
theorem commutator_mem_of_left {G : Type*} [Group G] {R : Subgroup G} {x y : G} (hx : x ∈ R)
    (hy : y ∈ Subgroup.normalizer (R : Set G)) : ⁅x, y⁆ ∈ R := by
  have h : y * x⁻¹ * y⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.1 hy x⁻¹).1 (R.inv_mem hx)
  have e : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e]
  exact R.mul_mem hx h

open scoped commutatorElement in
open Subgroup in
theorem commutator_mem_of_mem_normalizer {G : Type*} [Group G] {E : Subgroup G} {g x : G}
    (hg : g ∈ normalizer (E : Set G)) (hx : x ∈ E) : ⁅g, x⁆ ∈ E := by
  rw [commutatorElement_def]
  exact mul_mem ((mem_normalizer_iff.1 hg x).1 hx) (inv_mem hx)

open scoped commutatorElement in
theorem commutator_mem_of_normalizes {M : Type*} [Group M] {E : Subgroup M} {q : M}
    (hq : q ∈ Subgroup.normalizer (E : Set M)) {e : M} (he : e ∈ E) : ⁅q, e⁆ ∈ E := by
  have h1 : q * e * q⁻¹ ∈ E := (Subgroup.mem_normalizer_iff.1 hq e).1 he
  have : ⁅q, e⁆ = (q * e * q⁻¹) * e⁻¹ := by simp [commutatorElement_def]
  rw [this]
  exact E.mul_mem h1 (E.inv_mem he)

open scoped commutatorElement Matrix in
theorem commutator_mul_center_right {E : Type} [Group E] {a b w : E}
    (hw : w ∈ Subgroup.center E) : ⁅a, b * w⁆ = ⁅a, b⁆ := by
  have h := Subgroup.mem_center_iff.mp hw a⁻¹
  simp only [commutatorElement_def, mul_inv_rev]
  calc a * (b * w) * a⁻¹ * (w⁻¹ * b⁻¹) = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [← h]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem conjAut_pow_eq_one {Γ : Type*} [Group Γ] {H : Subgroup Γ} {g : Γ}
    (hg : g ∈ Subgroup.normalizer (H : Set Γ)) {p : ℕ} (hgp : g ^ p = 1) :
    (H.normalizerMonoidHom ⟨g, hg⟩) ^ p = 1 := by
  rw [← map_pow]
  have : (⟨g, hg⟩ : Subgroup.normalizer (H : Set Γ)) ^ p = 1 := Subtype.ext (by simpa using hgp)
  rw [this, map_one]

open scoped commutatorElement in
set_option linter.unusedSectionVars false in
theorem conj_comm_central {G : Type*} [Group G] {a v X : G} (ha : a * v = v * a) :
    ⁅a, v * X * v⁻¹⁆ = v * ⁅a, X⁆ * v⁻¹ := by
  have e : v⁻¹ * a * v = a := by
    calc v⁻¹ * a * v = v⁻¹ * (a * v) := by group
      _ = v⁻¹ * (v * a) := by rw [ha]
      _ = a := by group
  calc ⁅a, v * X * v⁻¹⁆ = v * ⁅v⁻¹ * a * v, X⁆ * v⁻¹ := by
        simp only [commutatorElement_def]
        group
    _ = v * ⁅a, X⁆ * v⁻¹ := by rw [e]

theorem conj_conj_apply_of_mem_centralizer {Y : Type*} [Group Y] {Lb : Subgroup Y} {c s : Y}
    (hc : c ∈ Subgroup.centralizer (Lb : Set Y)) (hs : s ∈ Subgroup.normalizer (Lb : Set Y))
    {w : Y} (hw : w ∈ Lb) : (c * s * c⁻¹) * w * (c * s * c⁻¹)⁻¹ = s * w * s⁻¹ := by
  have hcw : c⁻¹ * w * c = w := by
    have := Subgroup.mem_centralizer_iff.mp hc w hw
    rw [mul_assoc, this, inv_mul_cancel_left]
  have hsw : s * w * s⁻¹ ∈ Lb := (Subgroup.mem_normalizer_iff.mp hs w).mp hw
  have hc2 : c * (s * w * s⁻¹) * c⁻¹ = s * w * s⁻¹ := by
    have := Subgroup.mem_centralizer_iff.mp hc _ hsw
    rw [← this, mul_inv_cancel_right]
  calc (c * s * c⁻¹) * w * (c * s * c⁻¹)⁻¹ = c * (s * (c⁻¹ * w * c) * s⁻¹) * c⁻¹ := by group
    _ = c * (s * w * s⁻¹) * c⁻¹ := by rw [hcw]
    _ = s * w * s⁻¹ := hc2

open scoped commutatorElement in
theorem conj_eq_commutator_mul {G : Type*} [Group G] (x y : G) :
    x * y * x⁻¹ = ⁅x, y⁆ * y := by
  rw [commutatorElement_def, inv_mul_cancel_right]

theorem conj_mem_centralizer_map {𝔾 : Type*} [Group 𝔾] {K : Subgroup 𝔾} {b : 𝔾}
    (hb : b ∈ Subgroup.centralizer (K : Set 𝔾)) (g : 𝔾) :
    g * b * g⁻¹ ∈ Subgroup.centralizer ((K.map (MulAut.conj g).toMonoidHom : Subgroup 𝔾) :
      Set 𝔾) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, hk, rfl⟩
  have h := Subgroup.mem_centralizer_iff.mp hb k hk
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  calc g * k * g⁻¹ * (g * b * g⁻¹) = g * (k * b) * g⁻¹ := by group
    _ = g * (b * k) * g⁻¹ := by rw [h]
    _ = g * b * g⁻¹ * (g * k * g⁻¹) := by group

open scoped commutatorElement in
open Subgroup in
theorem conjugation_centralizer_singleton_eq {Y : Type*} [Group Y] (r c : Y) :
    (centralizer ({r} : Set Y)).map (MulAut.conj c).toMonoidHom =
      centralizer ({c * r * c⁻¹} : Set Y) := by
  ext x
  simp only [mem_map, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    calc c * y * c⁻¹ * (c * r * c⁻¹) = c * (y * r) * c⁻¹ := by group
      _ = c * (r * y) * c⁻¹ := by rw [hy]
      _ = c * r * c⁻¹ * (c * y * c⁻¹) := by group
  · intro hx
    refine ⟨c⁻¹ * x * c, ?_, by group⟩
    calc c⁻¹ * x * c * r = c⁻¹ * (x * (c * r * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * r * c⁻¹) * x) * c := by rw [hx]
      _ = r * (c⁻¹ * x * c) := by group

theorem cr_mem_centralizer_of_ker {X : Type} [Group X] {D : Subgroup X} {b : X}
    (hb : b ∈ Subgroup.normalizer (D : Set X)) (h : D.normalizerMonoidHom ⟨b, hb⟩ = 1) :
    b ∈ Subgroup.centralizer (D : Set X) := by
  have hmem : (⟨b, hb⟩ : Subgroup.normalizer (D : Set X)) ∈ D.normalizerMonoidHom.ker :=
    MonoidHom.mem_ker.mpr h
  rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at hmem
  exact hmem

open Subgroup in
theorem eqLocus_conj_eq_centralizer {D : Type*} [Group D] (t : D) :
    (MulAut.conj t).toMonoidHom.eqLocus (MonoidHom.id D) = centralizer {t} := by
  ext y
  rw [mem_centralizer_singleton_iff]
  change t * y * t⁻¹ = y ↔ y * t = t * y
  constructor
  · intro h
    calc y * t = t * y * t⁻¹ * t := by rw [h]
      _ = t * y := by group
  · intro h
    calc t * y * t⁻¹ = y * t * t⁻¹ := by rw [h]
      _ = y := by group

theorem eqLocus_mulAut_conj {G : Type*} [Group G] (g : G) :
    ((MulAut.conj g : MulAut G) : G →* G).eqLocus (MonoidHom.id G) = Subgroup.centralizer {g} := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  show (MulAut.conj g) x = x ↔ _
  rw [MulAut.conj_apply]
  constructor
  · intro h
    exact ((mul_inv_eq_iff_eq_mul.1 h).symm)
  · intro h
    rw [← h, mul_inv_cancel_right]

open Subgroup in
theorem eq_one_of_mem_centralizer_of_center_eq_bot {G : Type*} [Group G] {L : Subgroup G} (hZ : center ↥L = ⊥) :
    ∀ g ∈ L, g ∈ centralizer (L : Set G) → g = 1 := by
  intro g hg hgc
  have hmem : (⟨g, hg⟩ : ↥L) ∈ center ↥L :=
    Subgroup.mem_center_iff.2 fun k => Subtype.ext (Subgroup.mem_centralizer_iff.1 hgc k k.2)
  rw [hZ, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem eq_top_of_inner {X : Type*} [Group X] {F : Subgroup X} [F.Normal]
    (hC : Subgroup.centralizer (F : Set X) ≤ F)
    (hinner : ∀ φ : MulAut F, ∃ f : F, φ = MulAut.conj f) : F = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, hf⟩ := hinner (MulAut.conjNormal x)
  have hact : ∀ y ∈ F, x * y * x⁻¹ = (f : X) * y * (f : X)⁻¹ := by
    intro y hy
    have h := congrArg (fun φ : MulAut F => ((φ ⟨y, hy⟩ : F) : X)) hf
    simpa [MulAut.conjNormal_apply, MulAut.conj_apply] using h
  have hcent : (f : X)⁻¹ * x ∈ Subgroup.centralizer (F : Set X) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have h := hact y hy
    calc y * ((f : X)⁻¹ * x) = (f : X)⁻¹ * ((f : X) * y * (f : X)⁻¹) * x := by group
      _ = (f : X)⁻¹ * (x * y * x⁻¹) * x := by rw [h]
      _ = (f : X)⁻¹ * x * y := by group
  have h := F.mul_mem f.2 (hC hcent)
  rwa [mul_inv_cancel_left] at h

open scoped commutatorElement in
open Subgroup in
theorem excTL_comm_mul_central {Y : Type*} [Group Y] {a c y : Y} (hc : c ∈ center Y) :
    ⁅a * c, y⁆ = ⁅a, y⁆ := by
  have hcy : c * y * c⁻¹ = y := by
    rw [← mem_center_iff.1 hc y, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc a * c * y * (a * c)⁻¹ * y⁻¹ = a * (c * y * c⁻¹) * a⁻¹ * y⁻¹ := by group
    _ = a * y * a⁻¹ * y⁻¹ := by rw [hcy]

theorem fiveCard_normalizer_inf {G : Type} [Group G] {L : Subgroup G} {d y : G}
    (hd : d ∈ Subgroup.normalizer (L : Set G)) (hdy : d * y = y * d) :
    d ∈ Subgroup.normalizer ((L ⊓ Subgroup.centralizer ({y} : Set G) : Subgroup G) : Set G) := by
  have hdC : d ∈ Subgroup.normalizer
      ((Subgroup.centralizer ({y} : Set G) : Subgroup G) : Set G) :=
    Subgroup.le_normalizer (Subgroup.mem_centralizer_singleton_iff.mpr hdy)
  rw [Subgroup.mem_normalizer_iff] at hd hdC ⊢
  intro z
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hd z, hdC z]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem fiveCyc_mem_normalizer_inf {G : Type} [Group G] {L : Subgroup G} {z b : G}
    (hb : b ∈ normalizer (L : Set G)) (hbz : b * z = z * b) :
    b ∈ normalizer ((L ⊓ centralizer ({z} : Set G) : Subgroup G) : Set G) := by
  have hc : b⁻¹ * z = z * b⁻¹ := (Commute.inv_left hbz).eq
  rw [mem_normalizer_iff]
  intro h
  rw [mem_inf, mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    ← mem_normalizer_iff.1 hb h]
  refine and_congr_right fun _ => ?_
  have e1 : b * h * b⁻¹ * z = b * (h * z) * b⁻¹ := by
    calc b * h * b⁻¹ * z = b * h * (b⁻¹ * z) := by group
      _ = b * h * (z * b⁻¹) := by rw [hc]
      _ = b * (h * z) * b⁻¹ := by group
  have e2 : z * (b * h * b⁻¹) = b * (z * h) * b⁻¹ := by
    calc z * (b * h * b⁻¹) = (z * b) * h * b⁻¹ := by group
      _ = (b * z) * h * b⁻¹ := by rw [hbz]
      _ = b * (z * h) * b⁻¹ := by group
  rw [commute_iff_eq, commute_iff_eq, e1, e2]
  constructor
  · intro h1
    rw [h1]
  · intro h1
    simpa using h1

theorem fz410x_fz410_fusk_map_centralizer {G : Type} [Group G] (φ : G ≃* G) (X : Subgroup G) :
    (Subgroup.centralizer (X : Set G)).map φ.toMonoidHom =
      Subgroup.centralizer ((X.map φ.toMonoidHom : Subgroup G) : Set G) := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    obtain ⟨y', hy', rfl⟩ := hy
    have := congrArg φ (h y' hy')
    simpa using this
  · intro h y hy
    have := congrArg φ.symm (h (φ y) ⟨y, hy, rfl⟩)
    simpa using this

open scoped commutatorElement in
open Subgroup in
theorem ggComm_mul_central {G : Type*} [Group G] (a b c d : G)
    (hc : c ∈ center G) (hd : d ∈ center G) : ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
  have h1 : ⁅c, b * d⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hc (b * d)).symm
  have h2 : ⁅a, d⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hd a)
  rw [commutatorElement_mul_left_eq_conj_mul, h1, commutatorElement_mul_right_eq_mul_conj, h2]
  group

open scoped commutatorElement Pointwise in
open Subgroup in
theorem ggComm_mul_central_left {H : Type*} [Group H] (a b c : H) (hc : c ∈ center H) :
    ⁅a * c, b⁆ = ⁅a, b⁆ := by
  have hc' := Subgroup.mem_center_iff.mp hc
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_assoc a c b, ← hc' b]
  group

open scoped commutatorElement in
theorem ggCommutatorElement_center_mul {Q : Type*} [Group Q] {a b z₁ z₂ : Q}
    (h₁ : z₁ ∈ Subgroup.center Q) (h₂ : z₂ ∈ Subgroup.center Q) : ⁅z₁ * a, z₂ * b⁆ = ⁅a, b⁆ := by
  have c₁ := Subgroup.mem_center_iff.mp h₁
  have c₂ := Subgroup.mem_center_iff.mp h₂
  rw [commutatorElement_def, commutatorElement_def, ← c₁ a, ← c₂ b, _root_.mul_inv_rev,
    _root_.mul_inv_rev]
  have e3 : z₁ * (b * z₂) = (b * z₂) * z₁ := (c₁ _).symm
  calc a * z₁ * (b * z₂) * (z₁⁻¹ * a⁻¹) * (z₂⁻¹ * b⁻¹)
      = a * (z₁ * (b * z₂)) * z₁⁻¹ * a⁻¹ * (z₂⁻¹ * b⁻¹) := by group
    _ = a * ((b * z₂) * z₁) * z₁⁻¹ * a⁻¹ * (z₂⁻¹ * b⁻¹) := by rw [e3]
    _ = a * b * (z₂ * a⁻¹) * z₂⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * z₂) * z₂⁻¹ * b⁻¹ := by rw [c₂ a⁻¹]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem ggMem_centralizer_of_conj {G : Type} [Group G] {X : Subgroup G} {g : G}
    (h : ∀ y ∈ X, g * y * g⁻¹ = y) : g ∈ Subgroup.centralizer (X : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have h4 := h y hy
  calc y * g = (g * y * g⁻¹) * g := by rw [h4]
    _ = g * y := by group

theorem ggQ2xa_x_stable {G : Type} [Group G] {Bs : Subgroup G} {x : G} (hx : x ∈ Bs)
    {u : ↥Bs} (hu : Subgroup.zpowers (u : G) = Subgroup.zpowers x) {φ : MulAut ↥Bs}
    (hφu : φ u ∈ Subgroup.zpowers u) :
    φ ⟨x, hx⟩ ∈ Subgroup.zpowers (⟨x, hx⟩ : ↥Bs) := by
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hφu
  have hxmem : x ∈ Subgroup.zpowers (u : G) := by
    rw [hu]
    exact Subgroup.mem_zpowers x
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxmem
  have hux : (⟨x, hx⟩ : ↥Bs) = u ^ k := by
    apply Subtype.ext
    rw [Subgroup.coe_zpow, hk]
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨r, ?_⟩
  calc (⟨x, hx⟩ : ↥Bs) ^ r = (u ^ k) ^ r := by rw [hux]
    _ = u ^ (k * r) := (zpow_mul u k r).symm
    _ = u ^ (r * k) := by rw [mul_comm]
    _ = (u ^ r) ^ k := zpow_mul u r k
    _ = (φ u) ^ k := by rw [hr]
    _ = φ (u ^ k) := (map_zpow φ u k).symm
    _ = φ ⟨x, hx⟩ := by rw [← hux]

open scoped commutatorElement IsMulCommutative in
open Subgroup in
theorem h1b_mem_normalizer_inf_centralizer {G : Type*} [Group G] {P : Subgroup G} {c a : G}
    (hc : c ∈ normalizer (P : Set G)) (hca : c * a = a * c) :
    c ∈ normalizer ((P ⊓ Subgroup.centralizer ({a} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hP := Subgroup.mem_normalizer_iff.mp hc x
  have hca' : Commute c a := hca
  have hC : x ∈ Subgroup.centralizer ({a} : Set G) ↔
      c * x * c⁻¹ ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hx
      exact ((hca'.mul_left (show Commute x a from hx)).mul_left hca'.inv_left).eq
    · intro hx
      have hy : Commute (c * x * c⁻¹) a := hx
      have h2 : Commute (c⁻¹ * (c * x * c⁻¹) * c) a :=
        (hca'.inv_left.mul_left hy).mul_left hca'
      have e : c⁻¹ * (c * x * c⁻¹) * c = x := by group
      rw [e] at h2
      exact h2.eq
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hP, hC]

theorem inf_centralizer_conj_eq {M : Type*} [Group M] (K : Subgroup M) {g : M} (hg : g ∈ K)
    (t : M) :
    K ⊓ Subgroup.centralizer ({g * t * g⁻¹} : Set M) =
      (K ⊓ Subgroup.centralizer ({t} : Set M)).map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hx, hxt⟩
    refine ⟨g⁻¹ * x * g, ⟨K.mul_mem (K.mul_mem (K.inv_mem hg) hx) hg, ?_⟩, by group⟩
    calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hxt]
      _ = t * (g⁻¹ * x * g) := by group
  · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
    refine ⟨K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg), ?_⟩
    calc g * y * g⁻¹ * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
      _ = g * (t * y) * g⁻¹ := by rw [hyt]
      _ = g * t * g⁻¹ * (g * y * g⁻¹) := by group

open Subgroup in
theorem inf_centralizer_conj_eq_map_of_mem {M : Type*} [Group M] {P : Subgroup M} {g : M} (hg : g ∈ P)
    (t : M) : P ⊓ centralizer ({g * t * g⁻¹} : Set M) =
      (P ⊓ centralizer ({t} : Set M)).map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [mem_inf, mem_centralizer_singleton_iff, mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨hxP, hx⟩
    refine ⟨g⁻¹ * x * g, ⟨P.mul_mem (P.mul_mem (P.inv_mem hg) hxP) hg, ?_⟩, by group⟩
    calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx]
      _ = t * (g⁻¹ * x * g) := by group
  · rintro ⟨y, ⟨hyP, hy⟩, rfl⟩
    refine ⟨P.mul_mem (P.mul_mem hg hyP) (P.inv_mem hg), ?_⟩
    calc g * y * g⁻¹ * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
      _ = g * (t * y) * g⁻¹ := by rw [hy]
      _ = g * t * g⁻¹ * (g * y * g⁻¹) := by group

theorem inf_eq_bot_of_centralizes' {G : Type} [Group G] {K₁ K₂ : Subgroup G}
    (hc : K₁ ≤ Subgroup.centralizer (K₂ : Set G)) (hcen : Subgroup.center ↥K₁ = ⊥) :
    K₁ ⊓ K₂ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmem : (⟨x, hx.1⟩ : ↥K₁) ∈ Subgroup.center ↥K₁ := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_iff.1 (hc y.2) x hx.2).symm
  rw [hcen, Subgroup.mem_bot] at hmem
  rw [Subgroup.mem_bot]
  exact congrArg Subtype.val hmem

open Subgroup in
theorem innerCentralizer_map_equiv {M N : Type*} [Group M] [Group N] (σ : M ≃* N) (T : Subgroup M)
    (z : M) (h : centralizer (T : Set M) = zpowers z) :
    centralizer ((T.map σ.toMonoidHom : Subgroup N) : Set N) = zpowers (σ z) := by
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  rw [mem_centralizer_iff]
  have h1 : (∀ h' ∈ (T.map σ.toMonoidHom : Subgroup N), h' * σ y = σ y * h') ↔
      y ∈ centralizer (T : Set M) := by
    rw [mem_centralizer_iff]
    constructor
    · intro hh t ht
      have := hh (σ t) ⟨t, ht, rfl⟩
      exact σ.injective (by simpa using this)
    · rintro hh _ ⟨t, ht, rfl⟩
      simpa using congrArg σ (hh t ht)
  have h2 : σ y ∈ zpowers (σ z) ↔ y ∈ zpowers z := by
    rw [mem_zpowers_iff, mem_zpowers_iff]
    refine exists_congr fun k => ?_
    rw [← map_zpow]
    exact σ.injective.eq_iff
  rw [h2, ← h]
  exact h1

theorem kdSporC_center_eq_bot {Z : Type} [Group Z] {K : Subgroup Z}
    (hC : Subgroup.centralizer (K : Set Z) = ⊥) : Subgroup.center ↥K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have hxc : (x : Z) ∈ Subgroup.centralizer (K : Set Z) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hx ⟨h, hh⟩)
  rw [hC, Subgroup.mem_bot] at hxc
  exact Subtype.ext hxc

open scoped Classical Pointwise commutatorElement in
theorem kernel_conjugation_coverage_image {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H) {r : G} (hr : f r = 1)
    (A : Subgroup G) (M : Subgroup H) :
    ((Subgroup.centralizer ((A.map (MulAut.conj r).toMonoidHom) : Set G)) ⊓
      M.comap f).map f = (Subgroup.centralizer (A : Set G) ⊓ M.comap f).map f := by
  have hcent : (Subgroup.centralizer (A : Set G)).map (MulAut.conj r).toMonoidHom =
      Subgroup.centralizer ((A.map (MulAut.conj r).toMonoidHom) : Set G) := by
    apply le_antisymm
    · exact Subgroup.map_centralizer_le_centralizer_image _ _
    · intro g hg
      refine Subgroup.mem_map.mpr ⟨(MulAut.conj r).symm g, ?_,
        (MulAut.conj r).apply_symm_apply g⟩
      intro a ha
      apply (MulAut.conj r).injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using
        hg ((MulAut.conj r) a) (Subgroup.mem_map_of_mem _ ha)
  have hV : (M.comap f).map (MulAut.conj r).toMonoidHom = M.comap f := by
    ext g
    rw [Subgroup.mem_map_equiv]
    change f ((MulAut.conj r).symm g) ∈ M ↔ f g ∈ M
    simp only [MulAut.conj_symm_apply, map_mul, map_inv, hr, inv_one, one_mul, mul_one]
  calc
    _ = ((Subgroup.centralizer (A : Set G) ⊓ M.comap f).map
        (MulAut.conj r).toMonoidHom).map f := by
      rw [Subgroup.map_inf _ _ (MulAut.conj r).toMonoidHom (MulAut.conj r).injective,
        hcent, hV]
    _ = _ := by
      rw [Subgroup.map_map]
      congr 1
      ext a
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        MulAut.conj_apply, map_mul, map_inv, hr, one_mul, inv_one, mul_one]

theorem kernel_data_of_subgroupOf {G : Type*} [Group G] {C N : Subgroup G} (hNC : N ≤ C)
    (hN : (N.subgroupOf C).Normal)
    (hcen : Subgroup.centralizer ((N.subgroupOf C : Subgroup C) : Set C) ≤ N.subgroupOf C) :
    (∀ g ∈ C, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧ (∀ g ∈ C, (∀ n ∈ N, g * n = n * g) → g ∈ N) := by
  refine ⟨fun g hg n hn => ?_, fun g hg hgn => ?_⟩
  · have h := hN.conj_mem ⟨n, hNC hn⟩ (by rw [Subgroup.mem_subgroupOf]; exact hn) ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at h
    exact h
  · have h : (⟨g, hg⟩ : C) ∈ N.subgroupOf C := hcen (Subgroup.mem_centralizer_iff.2 fun n hn =>
      Subtype.ext (by
        rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hn
        exact (hgn n hn).symm))
    rwa [Subgroup.mem_subgroupOf] at h

theorem l113_mem_centralizer_zpowers {G : Type} [Group G] {a c : G} (h : a * c = c * a) :
    c ∈ Subgroup.centralizer (Subgroup.zpowers a : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  exact Commute.zpow_left (show Commute a c from h) k

open scoped commutatorElement in
open Subgroup in
theorem l3ao_comm_mul_central {G : Type} [Group G] (a b z w : G)
    (hz : z ∈ Subgroup.center G) (hw : w ∈ Subgroup.center G) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have hz' : ∀ x : G, x * z = z * x := Subgroup.mem_center_iff.1 hz
  have hw' : ∀ x : G, x * w = w * x := Subgroup.mem_center_iff.1 hw
  have hzc : ∀ y : G, z * y * z⁻¹ = y := fun y => by rw [← hz' y, mul_inv_cancel_right]
  have h1 : a * z * (b * w) * (a * z)⁻¹ = a * (b * w) * a⁻¹ := by
    rw [_root_.mul_inv_rev]
    calc a * z * (b * w) * (z⁻¹ * a⁻¹) = a * (z * (b * w) * z⁻¹) * a⁻¹ := by simp only [mul_assoc]
      _ = a * (b * w) * a⁻¹ := by rw [hzc]
  have h2 : a * (b * w) * a⁻¹ = a * b * a⁻¹ * w := by
    calc a * (b * w) * a⁻¹ = a * b * (w * a⁻¹) := by simp only [mul_assoc]
      _ = a * b * (a⁻¹ * w) := by rw [← hw' a⁻¹]
      _ = a * b * a⁻¹ * w := by simp only [mul_assoc]
  rw [commutatorElement_def, commutatorElement_def, h1, h2, _root_.mul_inv_rev]
  calc a * b * a⁻¹ * w * (w⁻¹ * b⁻¹) = a * b * a⁻¹ * (w * w⁻¹) * b⁻¹ := by simp only [mul_assoc]
    _ = a * b * a⁻¹ * b⁻¹ := by rw [mul_inv_cancel, mul_one]

open scoped commutatorElement in
open Subgroup in
theorem l55_map_centralizer_le {G : Type} [Group G] {H P : Subgroup G} (hPH : P ≤ H) :
    (centralizer ((P.subgroupOf H : Subgroup ↥H) : Set ↥H)).map H.subtype ≤
      centralizer (P : Set G) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_centralizer_iff]
  intro q hq
  have hq' : (⟨q, hPH hq⟩ : ↥H) ∈ P.subgroupOf H := hq
  have := mem_centralizer_iff.mp hz _ hq'
  exact congrArg Subtype.val this

theorem le_centralizer_map {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') {b : G}
    {P : Subgroup G} (hPC : P ≤ Subgroup.centralizer ({b} : Set G)) :
    P.map e.toMonoidHom ≤ Subgroup.centralizer ({e b} : Set G') := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have := Subgroup.mem_centralizer_singleton_iff.mp (hPC hx)
  change e x * e b = e b * e x
  rw [← map_mul, ← map_mul, this]

theorem le_centralizer_mul_of_le {G : Type} [Group G] {w₁ w₂ : G} {L : Subgroup G}
    (h₁ : L ≤ Subgroup.centralizer ({w₁} : Set G))
    (h₂ : L ≤ Subgroup.centralizer ({w₂} : Set G)) :
    L ≤ Subgroup.centralizer ({w₁ * w₂} : Set G) := fun k hk => by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have a := Subgroup.mem_centralizer_singleton_iff.mp (h₁ hk)
  have b := Subgroup.mem_centralizer_singleton_iff.mp (h₂ hk)
  calc k * (w₁ * w₂) = (k * w₁) * w₂ := by group
    _ = (w₁ * k) * w₂ := by rw [a]
    _ = w₁ * (k * w₂) := by group
    _ = w₁ * (w₂ * k) := by rw [b]
    _ = (w₁ * w₂) * k := by group

theorem le_normalizer_centralizer_of {G : Type*} [Group G] {K S : Subgroup G}
    (hS : K ≤ Subgroup.normalizer (S : Set G)) :
    K ≤ Subgroup.normalizer ((Subgroup.centralizer (S : Set G) : Subgroup G) : Set G) := by
  have key : ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer (S : Set G),
      k * g * k⁻¹ ∈ Subgroup.centralizer (S : Set G) := by
    intro k hk g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    intro s hs
    have hs' : k⁻¹ * s * k ∈ S := by
      have := (Subgroup.mem_normalizer_iff.mp (hS (inv_mem hk)) s).mp hs
      simpa using this
    have h := hg _ hs'
    calc s * (k * g * k⁻¹) = k * ((k⁻¹ * s * k) * g) * k⁻¹ := by group
      _ = k * (g * (k⁻¹ * s * k)) * k⁻¹ := by rw [h]
      _ = k * g * k⁻¹ * s := by group
  intro k hk
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨key k hk g, fun h => ?_⟩
  have := key k⁻¹ (inv_mem hk) _ h
  simpa [mul_assoc] using this

theorem le_normalizer_centralizer_of_le {Y : Type} [Group Y] {S H : Subgroup Y}
    (hH : H ≤ Subgroup.normalizer (S : Set Y)) :
    H ≤ Subgroup.normalizer ((Subgroup.centralizer (S : Set Y) : Subgroup Y) : Set Y) := by
  have fwd : ∀ g ∈ H, ∀ x ∈ Subgroup.centralizer (S : Set Y),
      g * x * g⁻¹ ∈ Subgroup.centralizer (S : Set Y) := by
    intro g hg x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro l hl
    have hl' : g⁻¹ * l * g ∈ S := by
      have := (Subgroup.mem_normalizer_iff.1 (hH hg) (g⁻¹ * l * g)).2 (by
        have e : g * (g⁻¹ * l * g) * g⁻¹ = l := by group
        rw [e]
        exact hl)
      exact this
    have hx' := hx _ hl'
    calc l * (g * x * g⁻¹) = g * ((g⁻¹ * l * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * l * g)) * g⁻¹ := by rw [hx']
      _ = (g * x * g⁻¹) * l := by group
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact fun hx => fwd h hh x hx
  · intro hx
    have := fwd h⁻¹ (Subgroup.inv_mem _ hh) _ hx
    simpa [mul_assoc] using this

open scoped Pointwise in
open Subgroup in
theorem le_normalizer_centralizer_of_le_normalizer {G : Type} [Group G] {K Q : Subgroup G}
    (hK : K ≤ normalizer (Q : Set G)) :
    K ≤ normalizer ((centralizer (Q : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro k hk c hc
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro q hq
  have hq' : k⁻¹ * q * k ∈ Q := (Subgroup.mem_normalizer_iff''.1 (hK hk) q).1 hq
  have h := hc _ hq'
  calc q * (k * c * k⁻¹) = k * ((k⁻¹ * q * k) * c) * k⁻¹ := by group
    _ = k * (c * (k⁻¹ * q * k)) * k⁻¹ := by rw [h]
    _ = k * c * k⁻¹ * q := by group

theorem lmap_centralizer {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y') (z : Y) :
    (Subgroup.centralizer ({z} : Set Y)).map e.toMonoidHom =
      Subgroup.centralizer ({e z} : Set Y') := by
  ext x'
  obtain ⟨x, rfl⟩ := e.surjective x'
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [← map_mul, ← map_mul, e.injective.eq_iff]

theorem map_centralizer_coe {G H : Type*} [Group G] [Group H] (e : G ≃* H) (F : Subgroup G) :
    (Subgroup.centralizer (F : Set G)).map (e : G →* H) =
      Subgroup.centralizer ((F.map (e : G →* H) : Subgroup H) : Set H) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hx
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨z, hz, rfl⟩
    have := hx z hz
    simp only [← map_mul, this]
  · intro hy
    rw [Subgroup.mem_centralizer_iff] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro z hz
    have h1 := hy (e z) ⟨z, hz, rfl⟩
    apply e.injective
    simp only [map_mul]
    simpa using h1

theorem map_centralizer_of_injective_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hφ : Function.Injective φ) (S : Subgroup G) :
    (Subgroup.centralizer (S : Set G)).map φ =
      φ.range ⊓ Subgroup.centralizer ((S.map φ : Subgroup H) : Set H) := by
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg φ ((Subgroup.mem_centralizer_iff.1 hy) s hs)
  · rintro ⟨⟨y, rfl⟩, h⟩
    refine ⟨y, Subgroup.mem_centralizer_iff.2 fun s hs => hφ ?_, rfl⟩
    rw [map_mul, map_mul]
    exact h (φ s) ⟨s, hs, rfl⟩

open Subgroup in
theorem map_centralizer_single {K M : Type*} [Group K] [Group M] (φ : K →* M)
    (hφ : Function.Injective φ) (y : K) :
    (centralizer ({y} : Set K)).map φ = φ.range ⊓ centralizer ({φ y} : Set M) := by
  ext z
  simp only [mem_map, mem_inf, MonoidHom.mem_range, mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, ha.map φ⟩
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨a, h.of_map hφ, rfl⟩

theorem map_centralizer_singleton_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (c : G) :
    (Subgroup.centralizer ({c} : Set G)).map e.toMonoidHom =
      Subgroup.centralizer ({e c} : Set H) := by
  ext z
  obtain ⟨g, rfl⟩ := e.surjective z
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, commute_map_iff e.injective]

theorem map_centralizer_singleton_eq_inf_range {T M : Type*} [Group T] [Group M] {f : T →* M}
    (hf : Function.Injective f) (t : T) :
    (Subgroup.centralizer ({t} : Set T)).map f =
      Subgroup.centralizer ({f t} : Set M) ⊓ f.range := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.map f, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    refine ⟨x, hf ?_, rfl⟩
    rw [map_mul, map_mul, hy]

theorem map_centralizer_subgroup {A B : Type} [Group A] [Group B] (e : A ≃* B) (Z : Subgroup A) :
    (Subgroup.centralizer (Z : Set A)).map e.toMonoidHom =
      Subgroup.centralizer ((Z.map e.toMonoidHom : Subgroup B) : Set B) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, Subgroup.coe_map,
    Set.mem_image, SetLike.mem_coe, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [← map_mul, ← map_mul, hx z hz]
  · intro hy
    refine ⟨e.symm y, fun z hz => ?_, e.apply_symm_apply y⟩
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hy (e z) ⟨z, hz, rfl⟩

open scoped commutatorElement in
theorem map_commutator_eq_one {G M : Type*} [Group G] [CommMonoid M] (χ : G →* M)
    (a b : G) : χ ⁅a, b⁆ = 1 := by
  have ha : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hb : χ b * χ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, mul_right_comm (χ a) (χ b) (χ a⁻¹),
    mul_assoc (χ a * χ a⁻¹), ha, hb, one_mul]

open Subgroup in
set_option linter.unusedSectionVars false in
theorem map_conj_cen {G : Type*} [Group G] (n x : G) :
    (centralizer ({x} : Set G)).map (MulAut.conj n).toMonoidHom =
      centralizer ({n * x * n⁻¹} : Set G) := by
  ext g
  rw [mem_map_equiv, MulAut.conj_symm_apply, mem_centralizer_singleton_iff,
    mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc g * (n * x * n⁻¹) = n * (n⁻¹ * g * n * x) * n⁻¹ := by group
      _ = n * (x * (n⁻¹ * g * n)) * n⁻¹ := by rw [h]
      _ = n * x * n⁻¹ * g := by group
  · intro h
    calc n⁻¹ * g * n * x = n⁻¹ * (g * (n * x * n⁻¹)) * n := by group
      _ = n⁻¹ * (n * x * n⁻¹ * g) * n := by rw [h]
      _ = x * (n⁻¹ * g * n) := by group

open Subgroup in
theorem map_conj_centralizer_inf_of_normalizer {M : Type*} [Group M] {H : Subgroup M} {c : M}
    (hc : c ∈ normalizer (H : Set M)) (y : M) :
    (centralizer {c * y * c⁻¹} ⊓ H).map (MulAut.conj c⁻¹).toMonoidHom = centralizer {y} ⊓ H := by
  ext z
  rw [mem_map, mem_inf, mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_inf, mem_centralizer_singleton_iff] at hw
    obtain ⟨hwc, hw⟩ := hw
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    refine ⟨?_, ?_⟩
    · calc c⁻¹ * w * c * y = c⁻¹ * (w * (c * y * c⁻¹)) * c := by group
        _ = c⁻¹ * ((c * y * c⁻¹) * w) * c := by rw [hwc]
        _ = y * (c⁻¹ * w * c) := by group
    · have h1 := (mem_normalizer_iff.mp (inv_mem hc) w).mp hw
      rwa [inv_inv] at h1
  · rintro ⟨hzy, hz⟩
    refine ⟨c * z * c⁻¹, mem_inf.mpr ⟨?_, (mem_normalizer_iff.mp hc z).mp hz⟩, ?_⟩
    · rw [mem_centralizer_singleton_iff]
      calc c * z * c⁻¹ * (c * y * c⁻¹) = c * (z * y) * c⁻¹ := by group
        _ = c * (y * z) * c⁻¹ := by rw [hzy]
        _ = c * y * c⁻¹ * (c * z * c⁻¹) := by group
    · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group

theorem map_conj_centralizer_sub {G : Type*} [Group G] (g : G) (S : Subgroup G) :
    (Subgroup.centralizer (S : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer ((S.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩ _ ⟨s, hs, rfl⟩
    calc g * s * g⁻¹ * (g * y * g⁻¹) = g * (s * y) * g⁻¹ := by group
      _ = g * (y * s) * g⁻¹ := by rw [hy s hs]
      _ = g * y * g⁻¹ * (g * s * g⁻¹) := by group
  · intro hx
    refine ⟨g⁻¹ * x * g, fun s hs => ?_, by group⟩
    have e := hx (g * s * g⁻¹) ⟨s, hs, rfl⟩
    calc s * (g⁻¹ * x * g) = g⁻¹ * ((g * s * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * s * g⁻¹)) * g := by rw [e]
      _ = g⁻¹ * x * g * s := by group

theorem map_conj_inf_centralizer_of_mem {G : Type*} [Group G] (M : Subgroup G) {w : G} (hw : w ∈ M)
    (d : G) : (M ⊓ Subgroup.centralizer {d}).map (MulAut.conj w).toMonoidHom =
      M ⊓ Subgroup.centralizer {w * d * w⁻¹} := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
    refine ⟨mul_mem (mul_mem hw hy) (inv_mem hw), ?_⟩
    calc w * y * w⁻¹ * (w * d * w⁻¹) = w * (y * d) * w⁻¹ := by group
      _ = w * (d * y) * w⁻¹ := by rw [hyc]
      _ = w * d * w⁻¹ * (w * y * w⁻¹) := by group
  · rintro ⟨hx, hxc⟩
    refine ⟨w⁻¹ * x * w, ⟨mul_mem (mul_mem (inv_mem hw) hx) hw, ?_⟩, by group⟩
    have h1 : d * (w⁻¹ * x * w) = w⁻¹ * (w * d * w⁻¹ * x) * w := by group
    have h2 : (w⁻¹ * x * w) * d = w⁻¹ * (x * (w * d * w⁻¹)) * w := by group
    show (w⁻¹ * x * w) * d = d * (w⁻¹ * x * w)
    rw [h2, hxc, ← h1]

theorem map_conj_zpowers {G : Type*} [Group G] (g v : G) :
    (Subgroup.zpowers v).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * v * g⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

open Subgroup in
theorem map_eqLocus_normalizerMonoidHom_eq {G : Type*} [Group G] {E : Subgroup G} {t : G}
    (hN : t ∈ normalizer (E : Set G)) :
    (MonoidHom.eqLocus (E.normalizerMonoidHom ⟨t, hN⟩).toMonoidHom (MonoidHom.id E)).map
      E.subtype = E ⊓ centralizer ({t} : Set G) := by
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_inf.2 ⟨y.2, ?_⟩
    have h1 : t * (y : G) * t⁻¹ = y := by
      rw [← Subgroup.normalizerMonoidHom_apply_apply_coe E ⟨t, hN⟩ y]
      exact congrArg Subtype.val hy
    rw [mem_centralizer_singleton_iff]
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  · intro hg
    obtain ⟨hgE, hgt⟩ := mem_inf.1 hg
    refine ⟨⟨g, hgE⟩, Subtype.ext ?_, rfl⟩
    change ((E.normalizerMonoidHom ⟨t, hN⟩ ⟨g, hgE⟩ : E) : G) = g
    rw [Subgroup.normalizerMonoidHom_apply_apply_coe]
    rw [mem_centralizer_singleton_iff] at hgt
    rw [← hgt, mul_inv_cancel_right]

theorem map_inf_centralizer_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (A B : Subgroup G) :
    (A ⊓ Subgroup.centralizer (B : Set G)).map f =
      A.map f ⊓ Subgroup.centralizer ((B.map f : Subgroup H) : Set H) := by
  ext y
  constructor
  · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, (Subgroup.mem_centralizer_iff.1 hc) b hb]
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    refine ⟨a, ⟨ha, Subgroup.mem_centralizer_iff.2 fun b hb => hf ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact (Subgroup.mem_centralizer_iff.1 hc) (f b) ⟨b, hb, rfl⟩

theorem map_inf_centralizer_singleton_of_injective {A B : Type*} [Group A] [Group B] {φ : A →* B}
    (hφ : Function.Injective φ) (X : Subgroup A) (a : A) :
    (X ⊓ Subgroup.centralizer ({a} : Set A)).map φ =
      X.map φ ⊓ Subgroup.centralizer ({φ a} : Set B) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, Subgroup.mem_centralizer_iff.mpr fun z hz => ?_⟩
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hc a (Set.mem_singleton a)]
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    refine ⟨x, ⟨hx, Subgroup.mem_centralizer_iff.mpr fun z hz => ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    apply hφ
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hc (φ a) (Set.mem_singleton _)

theorem map_le_centralizer_gen {M N : Type*} [Group M] [Group N] (f : M →* N) {X : Subgroup M}
    {b : M} (hX : X ≤ Subgroup.centralizer {b}) : X.map f ≤ Subgroup.centralizer {f b} := by
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.2
    ((Subgroup.mem_centralizer_singleton_iff.1 (hX hx)).map f)

theorem map_subtype_centralizer {G : Type*} [Group G] (K : Subgroup G) (x : K) :
    (Subgroup.centralizer {x}).map K.subtype = K ⊓ Subgroup.centralizer {(x : G)} := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, congrArg Subtype.val hy⟩
  · rintro ⟨hyK, hy⟩
    exact ⟨⟨y, hyK⟩, Subtype.ext hy, rfl⟩

theorem map_subtype_centralizer_eq {G : Type*} [Group G] {K : Subgroup G} (s : K) :
    (Subgroup.centralizer {s}).map K.subtype = K ⊓ Subgroup.centralizer {(s : G)} := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h.2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hh)
  · rintro ⟨hg, hc⟩
    refine ⟨⟨g, hg⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 hc)

theorem map_subtype_centralizer_eq_inf {G : Type*} [Group G] (H : Subgroup G) (F : Subgroup H) :
    (Subgroup.centralizer (F : Set H)).map H.subtype =
      H ⊓ Subgroup.centralizer ((F.map H.subtype : Subgroup G) : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hy z hz)
  · rintro ⟨hxH, hx⟩
    refine ⟨⟨x, hxH⟩, Subgroup.mem_centralizer_iff.2 fun z hz => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.1 hx _ ⟨z, hz, rfl⟩

theorem map_subtype_centralizer_of_subgroupOf {G : Type} [Group G] {C Q : Subgroup G} (hQC : Q ≤ C) :
    (Subgroup.centralizer (Q.subgroupOf C : Set ↥C)).map C.subtype =
      C ⊓ Subgroup.centralizer (Q : Set G) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.coe_subtype,
    Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.2, fun q hq => ?_⟩
    have := hz ⟨q, hQC hq⟩ (by rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]; exact hq)
    exact congrArg Subtype.val this
  · rintro ⟨hyC, hy⟩
    refine ⟨⟨y, hyC⟩, fun h hh => ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hh
    exact Subtype.ext (hy (h : G) hh)

theorem map_subtype_centralizer_subgroupOf_eq_inf {X : Type*} [Group X] {H Q : Subgroup X} (hQH : Q ≤ H) :
    (Subgroup.centralizer ((Q.subgroupOf H : Subgroup H) : Set H)).map H.subtype =
      Subgroup.centralizer (Q : Set X) ⊓ H := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Subgroup.mem_centralizer_iff.mpr fun q hq => ?_, x.2⟩
    have := Subgroup.mem_centralizer_iff.mp hx ⟨q, hQH hq⟩ (Subgroup.mem_subgroupOf.mpr hq)
    exact congrArg Subtype.val this
  · rintro ⟨hg, hgH⟩
    refine ⟨⟨g, hgH⟩, Subgroup.mem_centralizer_iff.mpr fun q hq => ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hg q (Subgroup.mem_subgroupOf.mp hq))

open Subgroup in
theorem mem_cent_iff' {G : Type*} [Group G] {x y : G} :
    x ∈ centralizer ({y} : Set G) ↔ x * y = y * x := Subgroup.mem_centralizer_singleton_iff

theorem mem_centralizer_conj_iff {M : Type*} [Group M] (g x c : M) :
    c ∈ Subgroup.centralizer {g * x * g⁻¹} ↔ g⁻¹ * c * g ∈ Subgroup.centralizer {x} := by
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc g⁻¹ * c * g * x = g⁻¹ * (c * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * c) * g := by rw [h]
      _ = x * (g⁻¹ * c * g) := by group
  · intro h
    calc c * (g * x * g⁻¹) = g * ((g⁻¹ * c * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * c * g)) * g⁻¹ := by rw [h]
      _ = g * x * g⁻¹ * c := by group

theorem mem_centralizer_mul {G : Type} [Group G] {x a b : G}
    (ha : x ∈ Subgroup.centralizer ({a} : Set G)) (hb : x ∈ Subgroup.centralizer ({b} : Set G)) :
    x ∈ Subgroup.centralizer ({a * b} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at ha hb ⊢
  calc x * (a * b) = x * a * b := by group
    _ = a * x * b := by rw [ha]
    _ = a * (x * b) := by group
    _ = a * (b * x) := by rw [hb]
    _ = a * b * x := by group

theorem mem_centralizer_one {G : Type*} [Group G] (a : G) :
    a ∈ Subgroup.centralizer ({1} : Set G) :=
  Subgroup.mem_centralizer_iff.2 fun g hg => by
    rw [Set.mem_singleton_iff.1 hg]
    simp

theorem mem_centralizer_singleton_iff' {X : Type} [Group X] (a x : X) :
    x ∈ Subgroup.centralizer ({a} : Set X) ↔ a * x = x * a := by
  simp [Subgroup.mem_centralizer_iff]

theorem mem_centralizer_singleton_of_comm {G : Type*} [Group G] {t u : G} (h : u * t = t * u) :
    u ∈ Subgroup.centralizer ({t} : Set G) := Subgroup.mem_centralizer_singleton_iff.2 h

theorem mem_centralizer_singleton_of_conj {H : Type*} [Group H] {a x : H}
    (h : a * x * a⁻¹ = x) : x ∈ Subgroup.centralizer ({a} : Set H) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

theorem mem_centralizer_singleton_of_conj_eq {X : Type} [Group X] {h a : X} (e : h * a * h⁻¹ = a) :
    h ∈ Subgroup.centralizer ({a} : Set X) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc h * a = h * a * h⁻¹ * h := by group
    _ = a * h := by rw [e]

open Subgroup in
theorem mem_centralizer_singleton_symm {Y : Type*} [Group Y] {x y : Y} (h : x ∈ centralizer ({y} : Set Y)) :
    y ∈ centralizer ({x} : Set Y) :=
  mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp h).symm

theorem mem_centralizer_subgroupOf_iff {Γ : Type*} [Group Γ] {B X : Subgroup Γ} (hBX : B ≤ X)
    (x : X) : x ∈ Subgroup.centralizer ((B.subgroupOf X : Subgroup X) : Set X) ↔
      (x : Γ) ∈ Subgroup.centralizer (B : Set Γ) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h b hb
    exact congrArg Subtype.val (h ⟨b, hBX hb⟩ hb)
  · intro h b hb
    exact Subtype.ext (h b hb)

theorem mem_centralizer_subtype_iff {G : Type*} [Group G] {C : Subgroup G} {c d : C} :
    c ∈ Subgroup.centralizer ({d} : Set C) ↔
      (c : G) ∈ Subgroup.centralizer ({(d : G)} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => h.map C.subtype, fun h => h.of_map C.subtype_injective⟩

theorem mem_centralizer_zpowers_of_mul_comm {G : Type*} [Group G] {g t : G} (h : g * t = t * g) :
    g ∈ Subgroup.centralizer (Subgroup.zpowers t : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact Commute.zpow_left (h.symm : Commute t g) k

open Subgroup in
theorem mem_normalizer_center {G : Type} [Group G] {W : Subgroup G} {g : G}
    (hg : g ∈ normalizer (W : Set G)) :
    g ∈ normalizer ((W ⊓ centralizer (W : Set G) : Subgroup G) : Set G) := by
  have key : ∀ x : G, x ∈ normalizer (W : Set G) → ∀ y ∈ W ⊓ centralizer (W : Set G),
      x * y * x⁻¹ ∈ W ⊓ centralizer (W : Set G) := by
    intro x hx y hy
    refine mem_inf.mpr ⟨(mem_normalizer_iff.mp hx y).mp (mem_inf.mp hy).1,
      mem_centralizer_iff.mpr fun a ha => ?_⟩
    have ha' : x⁻¹ * a * x ∈ W := by
      have := (mem_normalizer_iff.mp (inv_mem hx) a).mp ha
      rwa [inv_inv] at this
    have h1 := mem_centralizer_iff.mp (mem_inf.mp hy).2 _ ha'
    calc a * (x * y * x⁻¹) = x * ((x⁻¹ * a * x) * y) * x⁻¹ := by group
      _ = x * (y * (x⁻¹ * a * x)) * x⁻¹ := by rw [h1]
      _ = x * y * x⁻¹ * a := by group
  rw [mem_normalizer_iff]
  intro y
  refine ⟨key g hg y, fun hy => ?_⟩
  have h1 := key g⁻¹ (inv_mem hg) _ hy
  rwa [show g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y by group] at h1

theorem mem_normalizer_centralizer_of_inv {G : Type} [Group G] {c t : G}
    (ht : t * c * t⁻¹ = c⁻¹) :
    t ∈ Subgroup.normalizer (Subgroup.centralizer ({c} : Set G) : Set G) := by
  have key : ∀ g : G, g * c⁻¹ * g⁻¹ = c → ∀ x ∈ Subgroup.centralizer ({c} : Set G),
      g * x * g⁻¹ ∈ Subgroup.centralizer ({c} : Set G) := by
    intro g hg x hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    have hxc' : x * c⁻¹ = c⁻¹ * x := (Commute.inv_right (show Commute x c from hx)).eq
    calc g * x * g⁻¹ * c = g * x * g⁻¹ * (g * c⁻¹ * g⁻¹) := by rw [hg]
      _ = g * (x * c⁻¹) * g⁻¹ := by group
      _ = g * (c⁻¹ * x) * g⁻¹ := by rw [hxc']
      _ = (g * c⁻¹ * g⁻¹) * (g * x * g⁻¹) := by group
      _ = c * (g * x * g⁻¹) := by rw [hg]
  have hc2 : t * c⁻¹ * t⁻¹ = c := by
    calc t * c⁻¹ * t⁻¹ = (t * c * t⁻¹)⁻¹ := by group
      _ = c⁻¹⁻¹ := by rw [ht]
      _ = c := inv_inv c
  have hc3 : t⁻¹ * c⁻¹ * t⁻¹⁻¹ = c := by
    calc t⁻¹ * c⁻¹ * t⁻¹⁻¹ = t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ := by rw [ht]
      _ = c := by group
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact key t hc2 x
  · intro hx
    have h := key t⁻¹ hc3 _ hx
    have e : t⁻¹ * (t * x * t⁻¹) * t⁻¹⁻¹ = x := by group
    rwa [e] at h

open Subgroup in
theorem mem_normalizer_centralizer_of_mem {G : Type*} [Group G] {H : Subgroup G}
    {y : G} (hy : y ∈ normalizer (H : Set G)) :
    y ∈ normalizer (centralizer (H : Set G) : Set G) := by
  have key : ∀ z ∈ normalizer (H : Set G), ∀ c ∈ centralizer (H : Set G),
      z * c * z⁻¹ ∈ centralizer (H : Set G) := by
    intro z hz c hc
    refine mem_centralizer_iff.mpr fun x hx => ?_
    have hx' : z⁻¹ * x * z ∈ H := (mem_normalizer_iff''.mp hz x).mp hx
    have h1 := mem_centralizer_iff.mp hc _ hx'
    calc x * (z * c * z⁻¹) = z * ((z⁻¹ * x * z) * c) * z⁻¹ := by group
      _ = z * (c * (z⁻¹ * x * z)) * z⁻¹ := by rw [h1]
      _ = z * c * z⁻¹ * x := by group
  refine mem_normalizer_iff.mpr fun c => ⟨key y hy c, fun hc => ?_⟩
  have := key y⁻¹ (inv_mem hy) _ hc
  rwa [show y⁻¹ * (y * c * y⁻¹) * y⁻¹⁻¹ = c by group] at this

theorem mem_normalizer_centralizer_of_mem_normalizer {G : Type} [Group G] {B : Subgroup G} {x : G}
    (hB : x ∈ Subgroup.normalizer (B : Set G)) :
    x ∈ Subgroup.normalizer (Subgroup.centralizer (B : Set G) : Set G) := by
  have key : ∀ y ∈ Subgroup.normalizer (B : Set G), ∀ w ∈ Subgroup.centralizer (B : Set G),
      y * w * y⁻¹ ∈ Subgroup.centralizer (B : Set G) := by
    intro y hy w hw
    refine Subgroup.mem_centralizer_iff.mpr fun s hs => ?_
    have hs' : y⁻¹ * s * y ∈ B := by
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hy) s).mp hs
      simpa using this
    have h2 := Subgroup.mem_centralizer_iff.mp hw _ hs'
    calc s * (y * w * y⁻¹) = y * ((y⁻¹ * s * y) * w) * y⁻¹ := by group
      _ = y * (w * (y⁻¹ * s * y)) * y⁻¹ := by rw [h2]
      _ = y * w * y⁻¹ * s := by group
  refine Subgroup.mem_normalizer_iff.mpr fun w => ⟨key x hB w, fun hw => ?_⟩
  have := key x⁻¹ (Subgroup.inv_mem _ hB) _ hw
  simpa [mul_assoc] using this

theorem mem_normalizer_centralizer_singleton {G : Type} [Group G] {a c : G} (h : a * c = c * a) :
    a ∈ Subgroup.normalizer ((Subgroup.centralizer ({c} : Set G) : Subgroup G) : Set G) := by
  have key : ∀ a : G, Commute a c → ∀ g ∈ Subgroup.centralizer ({c} : Set G),
      a * g * a⁻¹ ∈ Subgroup.centralizer ({c} : Set G) := by
    intro a ha g hg
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    have hg' : Commute g c := hg
    exact (ha.mul_left hg').mul_left ha.inv_left
  have ha : Commute a c := h
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨key a ha g, fun hg => ?_⟩
  have := key a⁻¹ ha.inv_left _ hg
  simpa [mul_assoc] using this

theorem mem_normalizer_of_mem_centralizer' {G : Type*} [Group G] {A : Subgroup G} {x : G}
    (hx : x ∈ Subgroup.centralizer (A : Set G)) : x ∈ Subgroup.normalizer (A : Set G) := by
  refine Subgroup.mem_normalizer_iff.mpr fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · have h := Subgroup.mem_centralizer_iff.mp hx a ha
    rw [← h, mul_inv_cancel_right]
    exact ha
  · have h := Subgroup.mem_centralizer_iff.mp hx _ ha
    have e : a = x * a * x⁻¹ := by
      have h2 : x * a = x * (x * a * x⁻¹) := by rw [← h]; group
      exact mul_left_cancel h2
    rw [e]
    exact ha

theorem mem_normalizer_zpowers_of_mem_centralizer {A : Type} [Group A] {t x : A}
    (hx : x ∈ Subgroup.centralizer ({t} : Set A)) :
    x ∈ Subgroup.normalizer ((Subgroup.zpowers t : Subgroup A) : Set A) := by
  have hc : Commute x t := (Subgroup.mem_centralizer_iff.1 hx t (Set.mem_singleton t)).symm
  have key : ∀ s ∈ Subgroup.zpowers t, x * s * x⁻¹ = s := by
    intro s hs
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
    rw [mul_inv_eq_iff_eq_mul]
    exact (hc.zpow_right k).eq
  have key' : ∀ s ∈ Subgroup.zpowers t, x⁻¹ * s * x = s := by
    intro s hs
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
    rw [(hc.inv_left.zpow_right k).eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [key h hh]
    exact hh
  · intro hh
    have e := key' _ hh
    have e2 : h = x * h * x⁻¹ := by
      calc h = x⁻¹ * (x * h * x⁻¹) * x := by group
        _ = x * h * x⁻¹ := e
    rw [e2]
    exact hh

theorem mem_of_inf_conj_ne_bot {G : Type*} [Group G] {U M : Subgroup G}
    (hcent : ∀ u ∈ U, u ≠ 1 → Subgroup.centralizer ({u} : Set G) ≤ M)
    (hfus : ∀ u ∈ U, ∀ g : G, g⁻¹ * u * g ∈ U → ∃ m ∈ M, g⁻¹ * u * g = m⁻¹ * u * m)
    {g : G} (hg : U ⊓ U.map (MulAut.conj g).toMonoidHom ≠ ⊥) : g ∈ M := by
  obtain ⟨⟨v, hv⟩, hv1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hg
  obtain ⟨hvU, u, huU, huv⟩ := Subgroup.mem_inf.mp hv
  have huv' : g * u * g⁻¹ = v := by simpa [MulAut.conj_apply] using huv
  have hu1 : u ≠ 1 := by
    rintro rfl
    apply hv1
    ext
    simpa using huv'.symm
  have hconj : g⁻¹⁻¹ * u * g⁻¹ ∈ U := by simpa [huv'] using hvU
  obtain ⟨m, hmM, hm⟩ := hfus u huU g⁻¹ hconj
  have hcomm : m * g ∈ Subgroup.centralizer ({u} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 : g * u * g⁻¹ = m⁻¹ * u * m := by simpa using hm
    calc m * g * u = m * (g * u * g⁻¹) * g := by group
      _ = m * (m⁻¹ * u * m) * g := by rw [h1]
      _ = u * (m * g) := by group
  have hmg : m * g ∈ M := hcent u huU hu1 hcomm
  have : g = m⁻¹ * (m * g) := by group
  rw [this]
  exact M.mul_mem (M.inv_mem hmM) hmg

theorem mul_conj_eq_of_mem_centralizer {G : Type} [Group G] {x u : G}
    (hx : x ∈ Subgroup.centralizer ({u} : Set G)) : x * u * x⁻¹ = u := by
  rw [Subgroup.mem_centralizer_singleton_iff.1 hx, mul_assoc, mul_inv_cancel, mul_one]

theorem nonempty_centralizer_mulEquiv_of_isConj {Γ : Type*} [Group Γ] {z z' : Γ}
    (h : IsConj z z') :
    Nonempty (Subgroup.centralizer ({z} : Set Γ) ≃* Subgroup.centralizer ({z'} : Set Γ)) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have key : (Subgroup.centralizer ({z} : Set Γ)).map (MulAut.conj c).toMonoidHom =
      Subgroup.centralizer ({z'} : Set Γ) := by
    ext x
    rw [Subgroup.mem_map_equiv]
    simp only [Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
    constructor
    · intro hx
      rw [← hc]
      calc x * (c * z * c⁻¹) = c * (c⁻¹ * x * c * z) * c⁻¹ := by group
        _ = c * (z * (c⁻¹ * x * c)) * c⁻¹ := by rw [hx]
        _ = c * z * c⁻¹ * x := by group
    · intro hx
      rw [← hc] at hx
      calc c⁻¹ * x * c * z = c⁻¹ * (x * (c * z * c⁻¹)) * c := by group
        _ = c⁻¹ * ((c * z * c⁻¹) * x) * c := by rw [hx]
        _ = z * (c⁻¹ * x * c) := by group
  exact ⟨((MulAut.conj c).subgroupMap (Subgroup.centralizer ({z} : Set Γ))).trans
    (MulEquiv.subgroupCongr key)⟩

theorem normal_centralizer_of_normal {Q : Type*} [Group Q] (S : Subgroup Q) [hS : S.Normal] :
    (Subgroup.centralizer (S : Set Q)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hn ⊢
  intro h hh
  have h1 : g⁻¹ * h * g ∈ S := by simpa using hS.conj_mem h hh g⁻¹
  have h2 := hn _ h1
  calc h * (g * n * g⁻¹) = g * ((g⁻¹ * h * g) * n) * g⁻¹ := by group
    _ = g * (n * (g⁻¹ * h * g)) * g⁻¹ := by rw [h2]
    _ = g * n * g⁻¹ * h := by group

theorem normal_map_centralizer {G₁ G₂ : Type*} [Group G₁] [Group G₂] (q : G₁ →* G₂)
    (hq : Function.Surjective q) (hker : q.ker ≤ Subgroup.center G₁) (a : G₁) :
    (((Subgroup.centralizer ({a} : Set G₁)).map q).subgroupOf
      (Subgroup.centralizer ({q a} : Set G₂))).Normal := by
  have hle : (Subgroup.centralizer ({a} : Set G₁)).map q ≤
      Subgroup.centralizer ({q a} : Set G₂) := by
    rintro _ ⟨c, hc, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2
      (Commute.map (Subgroup.mem_centralizer_singleton_iff.1 hc) q)
  rw [Subgroup.normal_subgroupOf_iff hle]
  rintro _ k ⟨c, hc, rfl⟩ hk
  obtain ⟨g, rfl⟩ := hq k
  refine ⟨g * c * g⁻¹, ?_, by simp⟩
  have hk' := Subgroup.mem_centralizer_singleton_iff.1 hk
  have hw : g⁻¹ * a * g * a⁻¹ ∈ Subgroup.center G₁ := by
    apply hker
    rw [MonoidHom.mem_ker]
    have h1 : (q g)⁻¹ * q a * q g = q a := by
      calc (q g)⁻¹ * q a * q g = (q g)⁻¹ * (q a * q g) := by group
        _ = (q g)⁻¹ * (q g * q a) := by rw [← hk']
        _ = q a := by group
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1, mul_inv_cancel]
  have hc' := Subgroup.mem_centralizer_singleton_iff.1 (show c ∈ Subgroup.centralizer
    ({a} : Set G₁) from hc)
  show g * c * g⁻¹ ∈ Subgroup.centralizer ({a} : Set G₁)
  rw [Subgroup.mem_centralizer_singleton_iff]
  set w := g⁻¹ * a * g * a⁻¹ with hwdef
  have e : g⁻¹ * a * g = w * a := by rw [hwdef]; group
  have hcw : c * (g⁻¹ * a * g) = (g⁻¹ * a * g) * c := by
    rw [e]
    calc c * (w * a) = (c * w) * a := by group
      _ = (w * c) * a := by rw [Subgroup.mem_center_iff.1 hw c]
      _ = w * (c * a) := by group
      _ = w * (a * c) := by rw [hc']
      _ = (w * a) * c := by group
  calc (g * c * g⁻¹) * a = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by rw [hcw]
    _ = a * (g * c * g⁻¹) := by group

theorem normal_subgroupOf_inf_centralizer {G : Type*} [Group G] {H L : Subgroup G} (hLH : L ≤ H)
    (hLn : (L.subgroupOf H).Normal) :
    ((H ⊓ Subgroup.centralizer (L : Set G)).subgroupOf H).Normal := by
  refine ⟨fun c hc h => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hc ⊢
  refine ⟨(h * c * h⁻¹ : ↥H).2, ?_⟩
  show _ ∈ Subgroup.centralizer (L : Set G)
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  have hl' : (h : G)⁻¹ * l * (h : G) ∈ L := by
    have := (Subgroup.normal_subgroupOf_iff hLH).1 hLn l (h : G)⁻¹ hl (inv_mem h.2)
    simpa using this
  have hc2 := Subgroup.mem_centralizer_iff.1 hc.2 _ hl'
  calc l * ((h * c * h⁻¹ : ↥H) : G)
      = (h : G) * (((h : G)⁻¹ * l * (h : G)) * c) * (h : G)⁻¹ := by simp [mul_assoc]
    _ = (h : G) * (c * ((h : G)⁻¹ * l * (h : G))) * (h : G)⁻¹ := by rw [hc2]
    _ = _ := by simp [mul_assoc]

theorem not_mem_centralizer_of_faithful {X : Type} [Group X] {K A : Subgroup X}
    (hdisj : A ⊓ Subgroup.centralizer (K : Set X) = ⊥) {a : X} (ha : a ∈ A) (ha1 : a ≠ 1) :
    a ∉ Subgroup.centralizer (K : Set X) := by
  intro h
  have h' : a ∈ A ⊓ Subgroup.centralizer (K : Set X) := ⟨ha, h⟩
  rw [hdisj, Subgroup.mem_bot] at h'
  exact ha1 h'

open scoped Pointwise in
open Subgroup in
theorem off_normal_centralizer {G : Type*} [Group G] {Y W : Subgroup G}
    (hYW : Y ≤ normalizer (W : Set G)) :
    ((centralizer (W : Set G)).subgroupOf Y).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_subgroupOf, mem_centralizer_iff] at hn ⊢
  intro w hw
  have hg : (g : G)⁻¹ * w * (g : G) ∈ W := by
    have := (mem_normalizer_iff.1 (hYW (inv_mem g.2)) w).1 hw
    simpa using this
  have h := hn _ hg
  show w * ((g : G) * (n : G) * (g : G)⁻¹) = (g : G) * (n : G) * (g : G)⁻¹ * w
  calc w * ((g : G) * (n : G) * (g : G)⁻¹)
      = (g : G) * (((g : G)⁻¹ * w * (g : G)) * (n : G)) * (g : G)⁻¹ := by group
    _ = (g : G) * ((n : G) * ((g : G)⁻¹ * w * (g : G))) * (g : G)⁻¹ := by rw [h]
    _ = (g : G) * (n : G) * (g : G)⁻¹ * w := by group

theorem s39a1_conj_r_centralizer_map {G : Type} [Group G] (g : G) (I : Subgroup G) :
    Subgroup.centralizer ((I.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.centralizer (I : Set G)).map (MulAut.conj g).toMonoidHom := by
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff]
    intro i hi
    have hy' := Subgroup.mem_centralizer_iff.1 hy ((MulAut.conj g) i)
      (Subgroup.mem_map.2 ⟨i, hi, rfl⟩)
    apply (MulAut.conj g).injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact hy'
  · rw [Subgroup.coe_map]
    exact Subgroup.map_centralizer_le_centralizer_image _ _

open scoped commutatorElement in
theorem sec51_comm_mem_inf {G : Type} [Group G] {N K : Subgroup G} {l n : G} (hl : l ∈ K)
    (hn : n ∈ N) (hlN : l * n * l⁻¹ ∈ N) (hNK : ∀ m ∈ N, ∀ x ∈ K, m * x * m⁻¹ ∈ K) :
    ⁅l, n⁆ ∈ K ⊓ N := by
  refine ⟨?_, ?_⟩
  · have e : ⁅l, n⁆ = l * (n * l⁻¹ * n⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact K.mul_mem hl (hNK n hn _ (K.inv_mem hl))
  · have e : ⁅l, n⁆ = (l * n * l⁻¹) * n⁻¹ := commutatorElement_def l n
    rw [e]
    exact N.mul_mem hlN (N.inv_mem hn)

theorem self_mem_center_centralizer {G : Type*} [Group G] (g : G) :
    (⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ : Subgroup.centralizer ({g} : Set G)) ∈
      Subgroup.center (Subgroup.centralizer ({g} : Set G)) := by
  rw [Subgroup.mem_center_iff]
  intro y
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.2)

theorem subgroupOf_centralizer_normal {G : Type} [Group G] (B : Subgroup G) :
    (B.subgroupOf (Subgroup.centralizer (B : Set G))).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have hc := Subgroup.mem_centralizer_iff.mp g.2 x hx
  have e : ((g * x * g⁻¹ : ↥(Subgroup.centralizer (B : Set G))) : G) = x := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [← hc]
    group
  rw [e]
  exact hx

theorem suzFive_mem_centralizer_closure {G : Type*} [Group G] {S : Set G} {g : G}
    (h : ∀ s ∈ S, s * g = g * s) : g ∈ Subgroup.centralizer (Subgroup.closure S : Set G) := by
  have hle : Subgroup.closure S ≤ Subgroup.centralizer {g} :=
    (Subgroup.closure_le _).2 fun s hs => Subgroup.mem_centralizer_singleton_iff.2 (h s hs)
  exact Subgroup.mem_centralizer_iff.2 fun d hd =>
    Subgroup.mem_centralizer_singleton_iff.1 (hle hd)

open Subgroup in
theorem tabMThree_mulEquiv_cent {G H : Type} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nonempty (↥(centralizer ({x} : Set G)) ≃* ↥(centralizer ({e x} : Set H))) :=
  ⟨{ toFun := fun y => ⟨e y.1, Subgroup.mem_centralizer_singleton_iff.mpr (by
        simpa only [map_mul, Commute, SemiconjBy] using congrArg e
          (Subgroup.mem_centralizer_singleton_iff.mp y.2))⟩
     invFun := fun y => ⟨e.symm y.1, Subgroup.mem_centralizer_singleton_iff.mpr (by
        simpa only [map_mul, e.symm_apply_apply, Commute, SemiconjBy] using congrArg e.symm
          (Subgroup.mem_centralizer_singleton_iff.mp y.2))⟩
     left_inv := fun y => by ext; simp
     right_inv := fun y => by ext; simp
     map_mul' := fun y z => by ext; simp }⟩

theorem u1cb1_c_mem {G : Type} [Group G] {L : Subgroup G} {c : G}
    (hLc : L ≤ Subgroup.centralizer ({c} : Set G)) :
    c ∈ Subgroup.normalizer (L : Set G) := by
  have hcomm : ∀ l ∈ L, c * l * c⁻¹ = l := by
    intro l hl
    have h1 : l * c = c * l := Subgroup.mem_centralizer_singleton_iff.mp (hLc hl)
    rw [← h1, mul_assoc, mul_inv_cancel, mul_one]
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [hcomm h hh]
    exact hh
  · intro hh
    have h3 : c * (c * h * c⁻¹) * c⁻¹ = c * h * c⁻¹ := hcomm _ hh
    have h4 : c * (c * h * c⁻¹) = (c * h * c⁻¹) * c := mul_inv_eq_iff_eq_mul.mp h3
    have h5 : h = c * h * c⁻¹ := by
      calc h = c⁻¹ * (c * h * c⁻¹) * c := by group
        _ = c⁻¹ * ((c * h * c⁻¹) * c) := by rw [mul_assoc]
        _ = c⁻¹ * (c * (c * h * c⁻¹)) := by rw [h4]
        _ = c * h * c⁻¹ := by group
    rw [h5]
    exact hh

theorem uPiece_map_centralizer_le {K L : Type*} [Group K] [Group L] (c : K →* L) (V : Subgroup K) :
    (Subgroup.centralizer (V : Set K)).map c ≤
      Subgroup.centralizer ((V.map c : Subgroup L) : Set L) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨v, hv, rfl⟩
  rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hy v hv]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem uc22p22j_comm_central_mul {X : Type*} [Group X] {x z : X} (hz : z ∈ center X) (y : X) :
    ⁅y, x * z⁆ = ⁅y, x⁆ := by
  have h : z * y⁻¹ * z⁻¹ = y⁻¹ := by
    rw [← (Subgroup.mem_center_iff.1 hz y⁻¹)]
    group
  simp only [commutatorElement_def]
  calc y * (x * z) * y⁻¹ * (x * z)⁻¹ = y * x * (z * y⁻¹ * z⁻¹) * x⁻¹ := by group
    _ = y * x * y⁻¹ * x⁻¹ := by rw [h]

open scoped commutatorElement in
open Subgroup in
theorem uc22p22j_comm_mul_central {G : Type*} [Group G] {a c : G} (hc : c ∈ center G)
    (x : G) : ⁅a * c, x⁆ = ⁅a, x⁆ := by
  have h1 : c * x * c⁻¹ = x := by
    rw [← (mem_center_iff.mp hc x), mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc a * c * x * (a * c)⁻¹ * x⁻¹ = a * (c * x * c⁻¹) * a⁻¹ * x⁻¹ := by group
    _ = a * x * a⁻¹ * x⁻¹ := by rw [h1]

theorem y10xA_centralizer_singleton_eq {Q : Type} [Group Q] (g : Q) :
    Subgroup.centralizer ({g} : Set Q) =
      Subgroup.centralizer ((Subgroup.zpowers g : Subgroup Q) : Set Q) := by
  ext h
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hh k hk
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (SetLike.mem_coe.1 hk)
    exact (Commute.zpow_left (hh g (Set.mem_singleton g)) m).eq
  · intro hh k hk
    rw [Set.mem_singleton_iff] at hk
    rw [hk]
    exact hh g (SetLike.mem_coe.2 (Subgroup.mem_zpowers g))

theorem zjr_mem_centralizer_singleton {G : Type*} [Group G] {a g : G} :
    g ∈ Subgroup.centralizer ({a} : Set G) ↔ a * g = g * a := by
  simp [Subgroup.mem_centralizer_iff]

open Subgroup in
theorem zpowers_le_centralizer_zpowers {G : Type*} [Group G] (x : G) :
    zpowers x ≤ centralizer (zpowers x : Set G) := by
  intro y hy
  rw [mem_centralizer_iff]
  intro z hz
  obtain ⟨a, rfl⟩ := mem_zpowers_iff.1 hy
  obtain ⟨b, rfl⟩ := mem_zpowers_iff.1 hz
  exact (Commute.zpow_zpow_self x b a).eq

theorem zpowers_le_normalizer_of_le {G : Type} [Group G] {x : G} {L : Subgroup G}
    (hL : L ≤ Subgroup.centralizer ({x} : Set G)) :
    Subgroup.zpowers x ≤ Subgroup.normalizer (L : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro h hh l hl
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hh
  have hcomm : Commute l x := Subgroup.mem_centralizer_singleton_iff.mp (hL hl)
  have hxl : Commute (x ^ m) l := (hcomm.symm).zpow_left m
  rw [← hm, hxl.eq]
  simpa using hl

section

open Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normalizerMonoidHom_apply_val {L : Subgroup G} (r : G) (hr : r ∈ Subgroup.normalizer (L : Set G))
    (x : ↥L) : ((L.normalizerMonoidHom ⟨r, hr⟩ x : ↥L) : G) = r * x * r⁻¹ :=
  L.normalizerMonoidHom_apply_apply_coe ⟨r, hr⟩ x

end

section

open Polynomial Module Matrix
variable {G : Type} [Group G]

theorem k148f_normalizer_inf {G₀ : Subgroup G} {x b : G}
    (hb : b ∈ Subgroup.normalizer (G₀ : Set G)) (hxb : x * b = b * x) :
    b ∈ Subgroup.normalizer ((G₀ ⊓ Subgroup.centralizer {x} : Subgroup G) : Set G) := by
  have hbx : b ∈ Subgroup.centralizer ({x} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr hxb.symm
  have hbG := Subgroup.mem_normalizer_iff.mp hb
  have hbC := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hbx)
  exact Subgroup.mem_normalizer_iff.mpr fun h =>
    ⟨fun h' => ⟨(hbG h).mp h'.1, (hbC h).mp h'.2⟩, fun h' => ⟨(hbG h).mpr h'.1, (hbC h).mpr h'.2⟩⟩

end

section

open Subgroup
variable {A : Type*} [Group A]

theorem conj_mem_centralizer_singleton_iff (c x g : A) :
    c * x * c⁻¹ ∈ centralizer {c * g * c⁻¹} ↔ x ∈ centralizer {g} := by
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  exact Commute.conj_iff c

end

section

open Subgroup
variable {G : Type u} [Group G]

end

section

open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem centralizer_coe_eq_of_zpowers_eq {X : Subgroup G} {x : G} (h : zpowers x = X) :
    centralizer (X : Set G) = centralizer ({x} : Set G) := by
  rw [← h, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

theorem centralizer_map_conj_eq_map_centralizer (H : Subgroup G) (m : G) :
    centralizer ((H.map (MulAut.conj m).toMonoidHom : Subgroup G) : Set G) =
      (centralizer (H : Set G)).map (MulAut.conj m).toMonoidHom := by
  ext g
  constructor
  · intro hg
    refine ⟨m⁻¹ * g * m, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro h hh
    have := mem_centralizer_iff.1 hg (m * h * m⁻¹) ⟨h, hh, by simp [MulAut.conj_apply]⟩
    calc h * (m⁻¹ * g * m) = m⁻¹ * ((m * h * m⁻¹) * g) * m := by group
      _ = m⁻¹ * (g * (m * h * m⁻¹)) * m := by rw [this]
      _ = m⁻¹ * g * m * h := by group
  · rintro ⟨c, hc, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨h, hh, rfl⟩
    have := mem_centralizer_iff.1 hc h hh
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc m * h * m⁻¹ * (m * c * m⁻¹) = m * (h * c) * m⁻¹ := by group
      _ = m * (c * h) * m⁻¹ := by rw [this]
      _ = m * c * m⁻¹ * (m * h * m⁻¹) := by group

theorem centralizer_map_mulAut (α : MulAut G) (H : Subgroup G) :
    centralizer ((H.map α.toMonoidHom : Subgroup G) : Set G) =
      (centralizer (H : Set G)).map α.toMonoidHom := by
  ext g
  constructor
  · intro hg
    refine ⟨α.symm g, ?_, by simp⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro h hh
    have := mem_centralizer_iff.1 hg (α h) ⟨h, hh, rfl⟩
    apply α.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact this
  · rintro ⟨g, hg, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨h, hh, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, mem_centralizer_iff.1 hg h hh]

theorem conj_mem_center {W : Subgroup G} {s x : G}
    (hs : s ∈ normalizer (W : Set G)) (hx : x ∈ W ⊓ centralizer (W : Set G)) :
    s * x * s⁻¹ ∈ W ⊓ centralizer (W : Set G) := by
  obtain ⟨hxW, hxC⟩ := mem_inf.1 hx
  refine mem_inf.2 ⟨(mem_normalizer_iff.1 hs x).1 hxW, mem_centralizer_iff.2 fun w hw => ?_⟩
  have hw' : s⁻¹ * w * s ∈ W := by
    have h := (mem_normalizer_iff.1 (inv_mem hs) w).1 hw
    rwa [inv_inv] at h
  have hc := mem_centralizer_iff.1 hxC _ hw'
  calc w * (s * x * s⁻¹) = s * ((s⁻¹ * w * s) * x) * s⁻¹ := by group
    _ = s * (x * (s⁻¹ * w * s)) * s⁻¹ := by rw [hc]
    _ = s * x * s⁻¹ * w := by group

theorem i224_comm_mem_centralizer_left {W₀ : Subgroup G} {a b : G}
    (ha : a ∈ centralizer (W₀ : Set G)) (hb : b ∈ normalizer (W₀ : Set G)) :
    a * b * a⁻¹ * b⁻¹ ∈ centralizer (W₀ : Set G) := by
  rw [mem_centralizer_iff]
  intro w hw
  have hw' : b⁻¹ * w * b ∈ W₀ := by
    have h1 := (mem_normalizer_iff.1 hb (b⁻¹ * w * b)).2
    apply h1
    rwa [show b * (b⁻¹ * w * b) * b⁻¹ = w by group]
  have h2 : (b⁻¹ * w * b) * a = a * (b⁻¹ * w * b) := (mem_centralizer_iff.1 ha) _ hw'
  have h3 : w * a = a * w := (mem_centralizer_iff.1 ha) w hw
  calc w * (a * b * a⁻¹ * b⁻¹) = (w * a) * b * a⁻¹ * b⁻¹ := by group
    _ = a * w * b * a⁻¹ * b⁻¹ := by rw [h3]
    _ = a * b * ((b⁻¹ * w * b) * a⁻¹) * b⁻¹ := by group
    _ = a * b * (a⁻¹ * (b⁻¹ * w * b)) * b⁻¹ := by
        rw [show (b⁻¹ * w * b) * a⁻¹ = a⁻¹ * (b⁻¹ * w * b) by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h2, mul_assoc, mul_inv_cancel, mul_one]]
    _ = a * b * a⁻¹ * b⁻¹ * w := by group

theorem inv_mul_mul_mem_centralizer_of_mem_normalizer {P : Subgroup G} {n c : G}
    (hn : n ∈ normalizer (P : Set G)) (hc : c ∈ centralizer (P : Set G)) :
    n⁻¹ * c * n ∈ centralizer (P : Set G) := by
  rw [mem_centralizer_iff] at hc ⊢
  intro g hg
  have hg' : n * g * n⁻¹ ∈ P := (mem_normalizer_iff.mp hn g).mp hg
  have := hc _ hg'
  calc g * (n⁻¹ * c * n) = n⁻¹ * ((n * g * n⁻¹) * c) * n := by group
    _ = n⁻¹ * (c * (n * g * n⁻¹)) * n := by rw [this]
    _ = n⁻¹ * c * n * g := by group

theorem le_centralizer_of_forall_comm {U : Subgroup G}
    (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) {a : G} (ha : a ∈ U) :
    U ≤ centralizer ({a} : Set G) := fun b hb =>
  mem_centralizer_singleton_iff.mpr (hUc b hb a ha)

theorem le_normalizer_centralizer_self (K : Subgroup G) :
    K ≤ normalizer (centralizer (K : Set G) : Set G) :=
  (le_centralizer_iff.mp le_rfl).trans (Subgroup.centralizer_le_normalizer _)

set_option linter.unusedSectionVars false in
theorem map_centralizer_singleton_apply (κ : MulAut G) (x : G) :
    (centralizer ({x} : Set G)).map κ.toMonoidHom = centralizer ({κ x} : Set G) := by
  ext y
  rw [mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    commute_iff_eq, commute_iff_eq]
  constructor
  · intro h
    have := congrArg κ h
    simpa using this
  · intro h
    have := congrArg κ.symm h
    simpa using this

theorem mem_normalizer_inf_centralizer_of_mem {X Λ : Subgroup G} {y : G}
    (hX : y ∈ normalizer (X : Set G)) (hΛ : y ∈ normalizer (Λ : Set G)) :
    y ∈ normalizer ((X ⊓ centralizer (Λ : Set G) : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff] at hX hΛ ⊢
  intro z
  rw [mem_inf, mem_inf]
  refine and_congr (hX z) ?_
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h l hl
    have hl' : y⁻¹ * l * y ∈ Λ := (hΛ (y⁻¹ * l * y)).2 (by
      rwa [show y * (y⁻¹ * l * y) * y⁻¹ = l by group])
    calc l * (y * z * y⁻¹) = y * ((y⁻¹ * l * y) * z) * y⁻¹ := by group
      _ = y * (z * (y⁻¹ * l * y)) * y⁻¹ := by rw [h _ hl']
      _ = (y * z * y⁻¹) * l := by group
  · intro h l hl
    have hl' : y * l * y⁻¹ ∈ Λ := (hΛ l).1 hl
    calc l * z = y⁻¹ * ((y * l * y⁻¹) * (y * z * y⁻¹)) * y := by group
      _ = y⁻¹ * ((y * z * y⁻¹) * (y * l * y⁻¹)) * y := by rw [h _ hl']
      _ = z * l := by group

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {A : Subgroup G}

theorem subgroupOf_centralizer_eq (hA : A ≤ H) :
    centralizer (A.subgroupOf H : Set H) = (centralizer (A : Set G)).subgroupOf H := by
  ext x
  rw [mem_subgroupOf, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro hx a ha
    exact congrArg Subtype.val (hx ⟨a, hA ha⟩ (mem_subgroupOf.2 ha))
  · intro hx a ha
    exact Subtype.ext (hx a (mem_subgroupOf.1 ha))

end

section

open Subgroup
variable {G : Type*} [Group G] {L : Subgroup G}

theorem mem_centralizer_of_inf_eq_zpowers {t : G}
    (hKt : centralizer (L : Set G) ⊓ centralizer ({t} : Set G) = zpowers t) :
    t ∈ centralizer (L : Set G) :=
  (show t ∈ centralizer (L : Set G) ⊓ centralizer ({t} : Set G) from hKt ▸ mem_zpowers t).1

end

section

open Subgroup
variable {G : Type*} [Group G] {P : Subgroup G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem conj_mem_inf_centralizer_of_mem_normalizer {g : G}
    (hg : g ∈ normalizer (P : Set G)) {z : G} (hz : z ∈ P ⊓ centralizer (P : Set G)) :
    g * z * g⁻¹ ∈ P ⊓ centralizer (P : Set G) := by
  refine ⟨(Subgroup.mem_normalizer_iff.1 hg z).1 hz.1, mem_centralizer_iff.mpr fun x hx => ?_⟩
  have hx' : g⁻¹ * x * g ∈ P := (Subgroup.mem_normalizer_iff''.1 hg x).1 hx
  have hcomm := mem_centralizer_iff.1 hz.2 _ hx'
  calc x * (g * z * g⁻¹) = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * z * g⁻¹) * x := by group

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem inf_centralizer_self_subgroupOf (P : Subgroup G) :
    (P ⊓ centralizer (P : Set G)).subgroupOf P = Subgroup.center ↥P := by
  ext x
  simp only [mem_subgroupOf, Subgroup.mem_inf, SetLike.mem_coe, mem_centralizer_iff,
    Subgroup.mem_center_iff, Subtype.forall]
  exact ⟨fun h y hy => Subtype.ext (h.2 y hy),
    fun h => ⟨x.2, fun y hy => congrArg Subtype.val (h y hy)⟩⟩

end

section

open Subgroup
variable {G : Type*} [Group G] {V : Subgroup G}

theorem pg1_cen_le {x : G} (hx : x ∈ centralizer (V : Set G)) {v : G}
    (hv : v ∈ V) : x * v * x⁻¹ = v := by
  rw [← mem_centralizer_iff.1 hx v hv, mul_inv_cancel_right]

end

section

open Subgroup
variable {G : Type*} [Group G] {a : G} {J : Subgroup G}

theorem cKind_mem_centralizer (hJa : J ≤ centralizer {a}) :
    a ∈ centralizer (J : Set G) :=
  mem_centralizer_iff.mpr fun _ hj => mem_centralizer_singleton_iff.mp (hJa hj)

end

section

open Subgroup
variable {G : Type*} [Group G] {t : G}

theorem swapMap_conj_eq_of_le_centralizer {H : Subgroup G} (htH : H ≤ centralizer ({t} : Set G)) :
    H.map (MulAut.conj t).toMonoidHom = H := by
  refine le_antisymm ?_ fun τ hτ => ⟨τ, hτ, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    have hτt : τ * t = t * τ := mem_centralizer_singleton_iff.1 (htH hτ)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hτt, mul_inv_cancel_right]
    exact hτ
  · have hτt : τ * t = t * τ := mem_centralizer_singleton_iff.1 (htH hτ)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hτt, mul_inv_cancel_right]

end

section

open Subgroup
variable {G : Type*} {G' : Type*} [Group G] [Group G'] {ι : G →* G'}

end

section

open Subgroup
variable {G : Type} [Group G]

theorem centralizer_pair_subgroupOf (y : G) (s : ↥(centralizer ({y} : Set G))) :
    (centralizer ({(s : G), y} : Set G)).subgroupOf (centralizer ({y} : Set G)) =
      centralizer ({s} : Set ↥(centralizer ({y} : Set G))) := by
  ext ⟨g, hg⟩
  have hyg : y * g = g * y := mem_centralizer_iff.mp hg y (Set.mem_singleton y)
  rw [mem_subgroupOf, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Subtype.ext (h (s : G) (Set.mem_insert _ _))
  · intro h x hx
    rw [Set.mem_insert_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact congrArg Subtype.val (h s (Set.mem_singleton s))
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hyg

theorem map_centralizer_conj (h t : G) :
    (centralizer ({t} : Set G)).map (MulAut.conj h).toMonoidHom =
      centralizer ({h * t * h⁻¹} : Set G) := by
  ext x
  simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    calc h * y * h⁻¹ * (h * t * h⁻¹) = h * (y * t) * h⁻¹ := by group
      _ = h * (t * y) * h⁻¹ := by rw [hy]
      _ = h * t * h⁻¹ * (h * y * h⁻¹) := by group
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    calc h⁻¹ * x * h * t = h⁻¹ * (x * (h * t * h⁻¹)) * h := by group
      _ = h⁻¹ * (h * t * h⁻¹ * x) * h := by rw [hx]
      _ = t * (h⁻¹ * x * h) := by group

theorem map_inf_cent (S : Subgroup G) (K L : Subgroup ↥S) :
    (K ⊓ centralizer (L : Set ↥S)).map S.subtype =
      K.map S.subtype ⊓ centralizer ((L.map S.subtype : Subgroup G) : Set G) := by
  ext a
  simp only [mem_inf, mem_map, mem_centralizer_iff, coe_map, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨h, ⟨hK, hL⟩, rfl⟩
    refine ⟨⟨h, hK, rfl⟩, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    rw [← map_mul, ← map_mul, hL l hl]
  · rintro ⟨⟨h, hK, rfl⟩, hc⟩
    refine ⟨h, ⟨hK, fun l hl => S.subtype_injective ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact hc _ ⟨l, hl, rfl⟩

theorem normalizerMonoidHom_eq_conj_of_mem {H : Subgroup G} {y : G} (hy : y ∈ H)
    (hyN : y ∈ normalizer (H : Set G)) :
    H.normalizerMonoidHom ⟨y, hyN⟩ = MulAut.conj ⟨y, hy⟩ := by
  ext z
  rw [Subgroup.normalizerMonoidHom_apply_apply_coe, MulAut.conj_apply]
  rfl

theorem normalizer_cent_of_conj {a g : G}
    (h : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹) :
    g ∈ normalizer (centralizer ({a} : Set G) : Set G) := by
  have hc : ∀ x : G, Commute x a ↔ Commute (g * x * g⁻¹) a := by
    intro x
    have e : ∀ y z : G, Commute y z ↔ Commute (g * y * g⁻¹) (g * z * g⁻¹) := fun y z =>
      ⟨fun hyz => hyz.map (MulAut.conj g).toMonoidHom, fun hyz => by
        have := hyz.map (MulAut.conj g⁻¹).toMonoidHom
        simpa [MulAut.conj_apply, mul_assoc] using this⟩
    rw [e x a]
    rcases h with h | h
    · rw [h]
    · rw [h]
      exact Commute.inv_right_iff
  rw [mem_normalizer_iff]
  intro x
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  exact hc x

theorem z4o_conj_mem_centralizer {J : Subgroup G} {g c : G} (hg : g ∈ normalizer (J : Set G))
    (hc : c ∈ centralizer (J : Set G)) : g⁻¹ * c * g ∈ centralizer (J : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro j hj
  have hj' : g * j * g⁻¹ ∈ J := (Subgroup.mem_normalizer_iff.mp hg j).mp hj
  have h := Subgroup.mem_centralizer_iff.mp hc _ hj'
  calc j * (g⁻¹ * c * g) = g⁻¹ * ((g * j * g⁻¹) * c) * g := by group
    _ = g⁻¹ * (c * (g * j * g⁻¹)) * g := by rw [h]
    _ = g⁻¹ * c * g * j := by group

theorem zpowers_map_conj (y h : G) :
    (zpowers y).map (MulAut.conj h).toMonoidHom = zpowers (h * y * h⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem cen_le_centralizer_zpowers (q : G) :
    centralizer ({q} : Set G) ≤ centralizer (zpowers q : Set G) := by
  intro x hx
  rw [mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  exact (Commute.zpow_left (mem_centralizer_singleton_iff.mp hx).symm k).eq

omit [Finite G] in
theorem conj_mem_centralizer_of_mem_normalizer_zpowers {x n : G}
    (hn : n ∈ normalizer ((zpowers x : Subgroup G) : Set G)) {c : G}
    (hc : c ∈ centralizer ({x} : Set G)) : n * c * n⁻¹ ∈ centralizer ({x} : Set G) := by
  have h : n⁻¹ * x * n ∈ zpowers x := by
    have := (mem_normalizer_iff.mp (Subgroup.inv_mem _ hn) x).mp (mem_zpowers x)
    simpa using this
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
  have hck : (n⁻¹ * x * n) * c = c * (n⁻¹ * x * n) := by
    rw [← hk]
    exact ((Commute.zpow_left (show Commute x c from (mem_centralizer_singleton_iff.mp hc).symm)
      k)).eq
  rw [mem_centralizer_singleton_iff]
  calc n * c * n⁻¹ * x = n * (c * (n⁻¹ * x * n)) * n⁻¹ := by group
    _ = n * ((n⁻¹ * x * n) * c) * n⁻¹ := by rw [hck]
    _ = x * (n * c * n⁻¹) := by group

omit [Finite G] in
theorem le_normalizer_zpowers_of_le_centralizer {P : Subgroup G} {z : G}
    (hz : z ∈ centralizer (P : Set G)) : P ≤ normalizer ((zpowers z : Subgroup G) : Set G) :=
  (le_centralizer_iff.mp (zpowers_le.mpr hz)).trans (centralizer_le_normalizer _)

omit [Finite G] in
theorem map_centralizer_singleton_conj (x g : G) :
    (centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom =
      centralizer ({g * x * g⁻¹} : Set G) := by
  ext z
  simp only [Subgroup.mem_map, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨c, hc, rfl⟩
    calc g * c * g⁻¹ * (g * x * g⁻¹) = g * (c * x) * g⁻¹ := by group
      _ = g * (x * c) * g⁻¹ := by rw [hc]
      _ = g * x * g⁻¹ * (g * c * g⁻¹) := by group
  · intro hz
    refine ⟨g⁻¹ * z * g, ?_, by group⟩
    calc g⁻¹ * z * g * x = g⁻¹ * (z * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * x * g⁻¹ * z) * g := by rw [hz]
      _ = x * (g⁻¹ * z * g) := by group

omit [Finite G] in
theorem map_inf_center_eq {A X : Subgroup G} (hXA : X ≤ A) :
    (X.subgroupOf A ⊓ center ↥A).map A.subtype = X ⊓ centralizer (A : Set G) := by
  ext g
  constructor
  · rintro ⟨a, ⟨haX, haZ⟩, rfl⟩
    refine ⟨haX, mem_centralizer_iff.mpr fun b hb => ?_⟩
    exact congrArg Subtype.val (mem_center_iff.mp haZ ⟨b, hb⟩)
  · rintro ⟨hgX, hgC⟩
    refine ⟨⟨g, hXA hgX⟩, ⟨hgX, mem_center_iff.mpr fun b => Subtype.ext ?_⟩, rfl⟩
    exact mem_centralizer_iff.mp hgC b b.2

omit [Finite G] in
theorem mem_centralizer_bot (x : G) : x ∈ centralizer ((⊥ : Subgroup G) : Set G) :=
  mem_centralizer_iff.mpr fun g hg => by
    rw [show g = 1 from mem_bot.mp hg, one_mul, mul_one]

omit [Finite G] in
theorem spw_zpowers_conj (g x : G) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers (g * x * g⁻¹) := by
  rw [MonoidHom.map_zpowers]
  rfl

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {E : Subgroup G}

omit [Finite G] in
theorem ggL45_rhoK_eq_one_iff (E : Subgroup G) (x : ↥(normalizer (E : Set G))) :
    E.normalizerMonoidHom x = 1 ↔ (x : G) ∈ centralizer (E : Set G) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {Y : Subgroup G}

omit [Finite G] in
theorem conj_mem_center_of_normalizer {n z : G} (hn : n ∈ normalizer (Y : Set G))
    (hz : z ∈ Y ⊓ centralizer (Y : Set G)) : n * z * n⁻¹ ∈ Y ⊓ centralizer (Y : Set G) := by
  refine ⟨(mem_normalizer_iff.mp hn z).mp hz.1, mem_centralizer_iff.mpr fun h hh => ?_⟩
  have hh' : n⁻¹ * h * n ∈ Y := by
    have := (mem_normalizer_iff.mp (inv_mem hn) h).mp hh
    rwa [inv_inv] at this
  have hc := mem_centralizer_iff.mp hz.2 _ hh'
  calc h * (n * z * n⁻¹) = n * ((n⁻¹ * h * n) * z) * n⁻¹ := by group
    _ = n * (z * (n⁻¹ * h * n)) * n⁻¹ := by rw [hc]
    _ = n * z * n⁻¹ * h := by group

end

section

open Subgroup
variable {G : Type} [Group G] {L : Subgroup G}

theorem le_centralizer_of_mem_centralizer {z : G} (hz : z ∈ centralizer (L : Set G)) :
    L ≤ centralizer ({z} : Set G) := fun l hl =>
  mem_centralizer_singleton_iff.2 (mem_centralizer_iff.1 hz l hl)

end

section

open Subgroup
variable {H : Type} [Group H]

theorem coe_mem_centralizer_of_mem_center {X : Subgroup H} {z : ↥X} (hz : z ∈ center ↥X) :
    (z : H) ∈ centralizer (X : Set H) := by
  rw [mem_centralizer_iff]
  intro w hw
  exact congrArg Subtype.val (mem_center_iff.mp hz ⟨w, hw⟩)

theorem comm_of_center {S : Subgroup H} {z : H}
    (hZ : (center ↥S).map S.subtype = zpowers z) : z ∈ S ∧ ∀ s ∈ S, s * z = z * s := by
  have hz : z ∈ (center ↥S).map S.subtype := hZ ▸ mem_zpowers z
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨y.2, fun s hs => ?_⟩
  have := mem_center_iff.1 hy ⟨s, hs⟩
  exact congrArg Subtype.val this

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem normalizer_le_normalizer_centralizer_self {K : Subgroup H} :
    normalizer (K : Set H) ≤ normalizer (centralizer (K : Set H) : Set H) := by
  intro g hg
  rw [mem_normalizer_iff]
  intro x
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro hx k hk
    have hk' : g⁻¹ * k * g ∈ K := by
      have := (mem_normalizer_iff.mp (inv_mem hg) k).mp hk
      rwa [inv_inv] at this
    have h1 := hx _ hk'
    calc k * (g * x * g⁻¹) = g * ((g⁻¹ * k * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * k * g)) * g⁻¹ := by rw [h1]
      _ = g * x * g⁻¹ * k := by group
  · intro hx k hk
    have hk' : g * k * g⁻¹ ∈ K := (mem_normalizer_iff.mp hg k).mp hk
    have h1 := hx _ hk'
    calc k * x = g⁻¹ * ((g * k * g⁻¹) * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * (g * k * g⁻¹)) * g := by rw [h1]
      _ = x * k := by group

end

section

open Subgroup
variable {L : Type*} [Group L] (P : Subgroup L)

end

section

open Subgroup
variable {M : Type*} [Group M]

theorem map_conj_inf (n a b : M) :
    (centralizer ({a} : Set M) ⊓ centralizer ({b} : Set M)).map (MulAut.conj n).toMonoidHom =
      centralizer ({n * a * n⁻¹} : Set M) ⊓ centralizer ({n * b * n⁻¹} : Set M) := by
  ext y
  obtain ⟨z, rfl⟩ := (MulAut.conj n).surjective y
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply]
  exact and_congr (Commute.conj_iff n).symm (Commute.conj_iff n).symm

end

section

open Subgroup
variable {M : Type*} {G : Type*} [Group M] [Group G]

theorem map_centralizer_eq_range_inf {φ : M →* G} (hφ : Function.Injective φ) (D : Subgroup M) :
    (centralizer (D : Set M)).map φ =
      φ.range ⊓ centralizer ((D.map φ : Subgroup G) : Set G) := by
  ext z
  simp only [mem_map, mem_inf, MonoidHom.mem_range, mem_centralizer_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    rw [← map_mul, ← map_mul, ha d hd]
  · rintro ⟨⟨a, rfl⟩, h⟩
    refine ⟨a, fun d hd => ?_, rfl⟩
    apply hφ
    rw [map_mul, map_mul]
    exact h _ ⟨d, hd, rfl⟩

end

section

open Subgroup
variable {N : Type} [Group N] [Finite N] {L : Subgroup N}

omit [Finite N] in
theorem subgroupOf_centralizer_inf_eq (u : N) (hu : u ∈ L) :
    (centralizer ({u} : Set N) ⊓ L).subgroupOf L = centralizer ({(⟨u, hu⟩ : ↥L)} : Set ↥L) := by
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨h1, -⟩
    exact Subtype.ext h1
  · intro h1
    exact ⟨congrArg Subtype.val h1, x.2⟩

end

section

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

end

section

open Subgroup
variable {S : Type} [Group S]

theorem conj_mem_centralizer_of_commutator_mem_center {a h x : S} (hc : h * a * h⁻¹ * a⁻¹ ∈ center S)
    (hx : x ∈ centralizer ({a} : Set S)) : h * x * h⁻¹ ∈ centralizer ({a} : Set S) := by
  rw [mem_centralizer_singleton_iff] at hx ⊢
  have h1 : Commute (h * x * h⁻¹) (h * a * h⁻¹) := Commute.conj hx h
  have h2 : Commute (h * x * h⁻¹) (h * a * h⁻¹ * a⁻¹) := mem_center_iff.1 hc _
  have h3 := h2.inv_right.mul_right h1
  rw [show (h * a * h⁻¹ * a⁻¹)⁻¹ * (h * a * h⁻¹) = a by group] at h3
  exact h3

end

section

open Subgroup
variable {T : Type} [Group T]

theorem cen_sq_eq {g : T} (hg : g ^ 3 = 1) :
    centralizer ({g ^ 2} : Set T) = centralizer ({g} : Set T) := by
  apply le_antisymm
  · intro z hz
    rw [mem_centralizer_singleton_iff] at hz ⊢
    have h4 : g = (g ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hg, one_mul]
    rw [h4]
    exact (Commute.pow_left hz.symm 2).eq.symm
  · intro z hz
    rw [mem_centralizer_singleton_iff] at hz ⊢
    exact (Commute.pow_left hz.symm 2).eq.symm

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem centralizer_conj_singleton (u t : X) :
    Subgroup.centralizer ({t⁻¹ * u * t} : Set X) =
      (Subgroup.centralizer ({u} : Set X)).map (MulAut.conj t⁻¹).toMonoidHom := by
  ext z
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro h
    refine ⟨t * z * t⁻¹, ?_, by group⟩
    have : t⁻¹ * u * t * z = z * (t⁻¹ * u * t) := h
    calc u * (t * z * t⁻¹) = t * ((t⁻¹ * u * t) * z) * t⁻¹ := by group
      _ = t * (z * (t⁻¹ * u * t)) * t⁻¹ := by rw [this]
      _ = t * z * t⁻¹ * u := by group
  · rintro ⟨c, hc, rfl⟩
    have : u * c = c * u := hc
    calc t⁻¹ * u * t * (t⁻¹ * c * t⁻¹⁻¹) = t⁻¹ * (u * c) * t := by group
      _ = t⁻¹ * (c * u) * t := by rw [this]
      _ = t⁻¹ * c * t⁻¹⁻¹ * (t⁻¹ * u * t) := by group

theorem conj_eq_self_of_mem_centralizer {t d : X} (hd : d ∈ centralizer ({t} : Set X)) :
    MulAut.conj t d = d := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  exact (mem_centralizer_singleton_iff.mp hd).symm

theorem map_conj_eq_of_le_centralizer {Y : Subgroup X} {t : X}
    (ht : t ∈ centralizer (Y : Set X)) : Y.map (MulAut.conj t).toMonoidHom = Y := by
  have key : ∀ y ∈ Y, t * y * t⁻¹ = y := fun y hy => by
    rw [← mem_centralizer_iff.1 ht y hy, mul_inv_cancel_right]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change t * y * t⁻¹ ∈ Y
    rw [key y hy]
    exact hy
  · intro hx
    exact ⟨x, hx, key x hx⟩

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem mem_centralizer_of_mem_normalizer_of_mem_normal {D U : Subgroup X} [hD : D.Normal]
    (hDU : D ⊓ U = ⊥) {x : X} (hxD : x ∈ D) (hxN : x ∈ normalizer (U : Set X)) :
    x ∈ centralizer (U : Set X) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  have hu' : x⁻¹ * u * x ∈ U := (Subgroup.mem_normalizer_iff''.1 hxN u).1 hu
  have hzU : u⁻¹ * (x⁻¹ * u * x) ∈ U := U.mul_mem (U.inv_mem hu) hu'
  have hzD : u⁻¹ * (x⁻¹ * u * x) ∈ D := by
    have h1 : u⁻¹ * x⁻¹ * u⁻¹⁻¹ ∈ D := hD.conj_mem x⁻¹ (D.inv_mem hxD) u⁻¹
    have h2 : u⁻¹ * (x⁻¹ * u * x) = u⁻¹ * x⁻¹ * u⁻¹⁻¹ * x := by group
    rw [h2]
    exact D.mul_mem h1 hxD
  have hone : u⁻¹ * (x⁻¹ * u * x) = 1 := by
    have h := hDU ▸ Subgroup.mem_inf.2 ⟨hzD, hzU⟩
    simpa using h
  have h2 : x⁻¹ * u * x = u := (inv_mul_eq_one.1 hone).symm
  calc u * x = x * (x⁻¹ * u * x) := by group
    _ = x * u := by rw [h2]

end

section

open Subgroup
variable {X : Type} [Group X]

theorem centralizer_le_normalizer_of_le {Lb M : Subgroup X} (hM : M ≤ Lb) :
    centralizer (Lb : Set X) ≤ normalizer (M : Set X) :=
  (centralizer_le hM).trans (Subgroup.centralizer_le_normalizer _)

theorem map_centralizer_singleton_mulAut (φ : MulAut X) (b : X) :
    (centralizer ({b} : Set X)).map φ.toMonoidHom = centralizer ({φ b} : Set X) := by
  ext h
  simp only [mem_map, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg.map φ.toMonoidHom
  · intro hh
    refine ⟨φ.symm h, ?_, by simp⟩
    simpa using hh.map φ.symm.toMonoidHom

theorem shapeConj_map_centralizer (Q : Subgroup X) (x : X) :
    (centralizer (Q : Set X)).map (MulAut.conj x).toMonoidHom =
      centralizer ((Q.map (MulAut.conj x).toMonoidHom : Subgroup X) : Set X) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨q, hq, rfl⟩
    have h1 := mem_centralizer_iff.mp hw q hq
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc x * q * x⁻¹ * (x * w * x⁻¹) = x * (q * w) * x⁻¹ := by group
      _ = x * (w * q) * x⁻¹ := by rw [h1]
      _ = x * w * x⁻¹ * (x * q * x⁻¹) := by group
  · intro hy
    refine ⟨x⁻¹ * y * x, mem_centralizer_iff.mpr fun q hq => ?_, by
      simp [MulAut.conj_apply, mul_assoc]⟩
    have h1 := mem_centralizer_iff.mp hy (x * q * x⁻¹) ⟨q, hq, rfl⟩
    calc q * (x⁻¹ * y * x) = x⁻¹ * ((x * q * x⁻¹) * y) * x := by group
      _ = x⁻¹ * (y * (x * q * x⁻¹)) * x := by rw [h1]
      _ = x⁻¹ * y * x * q := by group

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem coe_normalizerMonoidHom_apply {L : Subgroup X} {g : X} (hg : g ∈ normalizer (L : Set X))
    (l : ↥L) : ((L.normalizerMonoidHom ⟨g, hg⟩ l : ↥L) : X) = g * l * g⁻¹ := rfl

omit [Finite X] in
theorem inf_centralizer_subgroupOf_eq {L : Subgroup X} {t : X} (htL : t ∈ L) :
    (L ⊓ centralizer ({t} : Set X)).subgroupOf L = centralizer ({⟨t, htL⟩} : Set ↥L) := by
  ext w
  rw [mem_subgroupOf, mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  exact ⟨fun h => Subtype.ext h.2, fun h => ⟨w.2, congrArg Subtype.val h⟩⟩

end

section

open Subgroup
variable {X : Type} [Group X] {t : X}

theorem commute_t_of_mem_C {g : X} (hg : g ∈ centralizer ({t} : Set X)) : g * t = t * g :=
  mem_centralizer_singleton_iff.mp hg

theorem t_mem_C : t ∈ centralizer ({t} : Set X) := mem_centralizer_singleton_iff.mpr rfl

end

section

open Subgroup
variable {X : Type} {Y : Type} [Group X] [Group Y]

theorem centralizer_map (e : X ≃* Y) (z : X) :
    centralizer ({e z} : Set Y) = (centralizer ({z} : Set X)).map e.toMonoidHom := by
  ext y
  simp only [mem_centralizer_singleton_iff, mem_map]
  constructor
  · intro h
    refine ⟨e.symm y, ?_, by simp⟩
    apply e.injective
    simp [map_mul, h.eq]
  · rintro ⟨x, hx, rfl⟩
    simpa using hx.map e.toMonoidHom

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem centralizer_conj_eq (g x : Y) :
    centralizer ({g * x * g⁻¹} : Set Y) =
      (centralizer ({x} : Set Y)).map (MulAut.conj g).toMonoidHom := by
  ext y
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
  constructor
  · intro h
    calc g⁻¹ * y * g * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * x * g⁻¹ * y) * g := by rw [h]
      _ = x * (g⁻¹ * y * g) := by group
  · intro h
    calc y * (g * x * g⁻¹) = g * (g⁻¹ * y * g * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [h]
      _ = g * x * g⁻¹ * y := by group

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y}

end

section

open Subgroup
variable {Γ : Type*} [Group Γ]

theorem normal_zpowers_of_mem_center {y : Γ} (hy : y ∈ center Γ) : (zpowers y).Normal :=
  Subgroup.normal_of_le_center ((zpowers_le).mpr hy)

end

section

open Subgroup
variable {Γ : Type*} [Group Γ] {Hs : Subgroup Γ}

end

section

open Subgroup
variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
theorem map_conj_inf_centralizer_of_mem_normalizer {Γ : Subgroup Ω} {c : Ω}
    (hc : c ∈ normalizer (Γ : Set Ω)) (t : Ω) :
    (Γ ⊓ centralizer ({t} : Set Ω)).map (MulAut.conj c).toMonoidHom =
      Γ ⊓ centralizer ({c * t * c⁻¹} : Set Ω) := by
  ext y
  rw [mem_map_equiv, MulAut.conj_symm_apply, mem_inf, mem_inf, mem_centralizer_singleton_iff,
    mem_centralizer_singleton_iff]
  have h1 : c⁻¹ * y * c ∈ Γ ↔ y ∈ Γ := by
    rw [mem_normalizer_iff] at hc
    rw [hc, show c * (c⁻¹ * y * c) * c⁻¹ = y by group]
  rw [h1]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · calc y * (c * t * c⁻¹) = c * ((c⁻¹ * y * c) * t) * c⁻¹ := by group
      _ = c * (t * (c⁻¹ * y * c)) * c⁻¹ := by rw [h]
      _ = c * t * c⁻¹ * y := by group
  · calc c⁻¹ * y * c * t = c⁻¹ * (y * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * (c * t * c⁻¹ * y) * c := by rw [h]
      _ = t * (c⁻¹ * y * c) := by group

end

section

open Subgroup Equiv
variable {α : Type*}

theorem comm_of_mem_cent {x c : Perm α} (hc : c ∈ centralizer ({x} : Set (Perm α))) :
    c * x = x * c :=
  ((mem_centralizer_iff.1 hc) x (Set.mem_singleton x)).symm

end

section

open scoped BigOperators Classical
variable {G : Type} [Group G]

omit [Group G] in
theorem centralizer_zpowers' [Group G] (u : G) :
    Subgroup.centralizer (Subgroup.zpowers u : Set G) = Subgroup.centralizer {u} := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

end

section

open scoped Classical
variable {G : Type u} [Group G]

theorem centralizer_map_subtype (K : Subgroup G) (A : Subgroup K) :
    (Subgroup.centralizer ((A.map K.subtype) : Set G)).subgroupOf K =
      Subgroup.centralizer (A : Set K) := by
  ext k
  change (k : G) ∈ Subgroup.centralizer ((A.map K.subtype) : Set G) ↔ _
  constructor
  · intro hk
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hk (a : G)
      (Subgroup.mem_map_of_mem K.subtype ha))
  · intro hk
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    obtain ⟨aK, haK, heq⟩ := Subgroup.mem_map.mp ha
    rw [← heq]
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hk aK haK)

end

section

open scoped Classical
variable {G : Type*} [Group G]

theorem conj_mem_centralizer_of_mem_normalizer {T : Subgroup G} {g c : G}
    (hg : g ∈ Subgroup.normalizer (T : Set G)) (hc : c ∈ Subgroup.centralizer (T : Set G)) :
    g * c * g⁻¹ ∈ Subgroup.centralizer (T : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro y hy
  have h := hc _ ((Subgroup.mem_normalizer_iff''.mp hg y).mp hy)
  calc y * (g * c * g⁻¹) = g * ((g⁻¹ * y * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * y * g)) * g⁻¹ := by rw [h]
    _ = g * c * g⁻¹ * y := by group

end

section

open scoped Classical
variable {G : Type*} [Group G] {t : G}

theorem self_mem_centralizer (t : G) : t ∈ Subgroup.centralizer ({t} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl

end

section

open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem tmOver_map_normalizerMonoidHom {X : Subgroup G} (a : normalizer (X : Set G))
    (K : Subgroup X) :
    (K.map (X.normalizerMonoidHom a).toMonoidHom).map X.subtype =
      (K.map X.subtype).map (MulAut.conj (a : G)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end

section

open scoped IsMulCommutative
open scoped commutatorElement
open Subgroup
variable {H : Type*} [Group H]

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem partIM_centralizer_subgroupOf {A H₁ : Subgroup G} (hA : A ≤ H₁) :
    Subgroup.centralizer ((A.subgroupOf H₁ : Subgroup ↥H₁) : Set ↥H₁) =
      (Subgroup.centralizer (A : Set G)).subgroupOf H₁ := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h a ha
    exact congrArg Subtype.val (h ⟨a, hA ha⟩ (by simpa [Subgroup.mem_subgroupOf] using ha))
  · intro h a ha
    exact Subtype.ext (h a ha)

end

section

open scoped IsMulCommutative Pointwise
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem centralizer_normal_normalizer (H : Subgroup X) :
    ((Subgroup.centralizer (H : Set X)).subgroupOf (Subgroup.normalizer (H : Set X))).Normal := by
  rw [← Subgroup.normalizerMonoidHom_ker]
  exact MonoidHom.normal_ker _

end

section

open scoped IsMulCommutative commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped IsMulCommutative commutatorElement
variable {D : Type*} [Group D]

lemma commutatorElement_eq_one_of_mem_center_left {z : D} (hz : z ∈ Subgroup.center D) (b : D) : ⁅z, b⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz b).symm

end

section

open scoped Matrix
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_self_eq_of_centralizes {X : Subgroup G} {l v : G}
    (hl : l ∈ Subgroup.centralizer (X : Set G)) (hv : v ∈ X) : l * v * l⁻¹ = v := by
  rw [← Subgroup.mem_centralizer_iff.mp hl v hv, mul_inv_cancel_right]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem map_centralizer_singleton_of_apply_eq {α : MulAut G} {x : G} (hx : α x = x) :
    (centralizer ({x} : Set G)).map α.toMonoidHom = centralizer ({x} : Set G) := by
  ext g
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh' : h * x = x * h := mem_centralizer_singleton_iff.1 hh
    rw [mem_centralizer_singleton_iff]
    change α h * x = x * α h
    rw [← hx, ← map_mul, hh', map_mul]
  · intro hg
    have hg' : g * x = x * g := mem_centralizer_singleton_iff.1 hg
    refine ⟨α.symm g, ?_, α.apply_symm_apply g⟩
    rw [mem_centralizer_singleton_iff]
    have hx' : α.symm x = x := by rw [MulEquiv.symm_apply_eq, hx]
    change α.symm g * x = x * α.symm g
    rw [← hx', ← map_mul, hg', map_mul]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem map_centralizer_mulAut (φ : G ≃* G) (E : Subgroup G) :
    (centralizer (E : Set G)).map φ.toMonoidHom =
      centralizer ((E.map φ.toMonoidHom : Subgroup G) : Set G) := by
  ext z
  rw [mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · rintro hz _ ⟨e, he, rfl⟩
    have h1 := congrArg φ (hz e he)
    rwa [map_mul, map_mul, φ.apply_symm_apply] at h1
  · intro hz e he
    apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply]
    exact hz (φ e) ⟨e, he, rfl⟩

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] {L : Subgroup G}

theorem centralizer_normalized {m : G} (hm : m ∈ normalizer (L : Set G)) {c : G}
    (hc : c ∈ centralizer (L : Set G)) : m * c * m⁻¹ ∈ centralizer (L : Set G) := by
  rw [mem_centralizer_iff] at hc ⊢
  intro l hl
  have hl' : m⁻¹ * l * m⁻¹⁻¹ ∈ L := (mem_normalizer_iff.mp (inv_mem hm) l).mp hl
  rw [inv_inv] at hl'
  have h1 := hc _ hl'
  calc l * (m * c * m⁻¹) = m * ((m⁻¹ * l * m) * c) * m⁻¹ := by group
    _ = m * (c * (m⁻¹ * l * m)) * m⁻¹ := by rw [h1]
    _ = m * c * m⁻¹ * l := by group

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem centralizer_map_conj_eq (A : Subgroup G) (g : G) :
    centralizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (centralizer (A : Set G)).map (MulAut.conj g).toMonoidHom := by
  ext z
  simp only [mem_centralizer_iff, mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hz
    refine ⟨g⁻¹ * z * g, fun a ha => ?_, by group⟩
    have := hz (g * a * g⁻¹) ⟨a, ha, rfl⟩
    calc a * (g⁻¹ * z * g) = g⁻¹ * ((g * a * g⁻¹) * z) * g := by group
      _ = g⁻¹ * (z * (g * a * g⁻¹)) * g := by rw [this]
      _ = (g⁻¹ * z * g) * a := by group
  · rintro ⟨y, hy, rfl⟩ _ ⟨a, ha, rfl⟩
    have := hy a ha
    calc g * a * g⁻¹ * (g * y * g⁻¹) = g * (a * y) * g⁻¹ := by group
      _ = g * (y * a) * g⁻¹ := by rw [this]
      _ = g * y * g⁻¹ * (g * a * g⁻¹) := by group

theorem inf_centralizer_mul_of_mem {L : Subgroup G} {s c : G}
    (hc : c ∈ centralizer (L : Set G)) :
    L ⊓ centralizer ({s * c} : Set G) = L ⊓ centralizer ({s} : Set G) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨hxL, hx⟩
    refine ⟨hxL, ?_⟩
    have hc' : x * c = c * x := Subgroup.mem_centralizer_iff.mp hc x hxL
    exact mul_right_cancel (show (x * s) * c = (s * x) * c from by
      calc (x * s) * c = x * (s * c) := by group
        _ = (s * c) * x := hx
        _ = s * (c * x) := by group
        _ = s * (x * c) := by rw [← hc']
        _ = (s * x) * c := by group)
  · rintro ⟨hxL, hx⟩
    refine ⟨hxL, ?_⟩
    have hc' : x * c = c * x := Subgroup.mem_centralizer_iff.mp hc x hxL
    calc x * (s * c) = (x * s) * c := by group
      _ = (s * x) * c := by rw [hx]
      _ = s * (x * c) := by group
      _ = s * (c * x) := by rw [hc']
      _ = (s * c) * x := by group

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem coe_mem_centralizer_map {E : Subgroup L} {l : L} (hl : l ∈ centralizer (E : Set L)) :
    (l : G) ∈ centralizer ((E.map L.subtype : Subgroup G) : Set G) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨e, he, rfl⟩
  exact congrArg Subtype.val (mem_centralizer_iff.1 hl e he)

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] {L : Subgroup G} [Finite G]

end

section

open scoped Pointwise
open Subgroup
variable {Γ : Type*} [Group Γ]

set_option linter.unusedSectionVars false in
theorem mem_normalizer_centralizer_of_commute {g t : Γ} (hg : g * t = t * g) :
    g ∈ normalizer ((centralizer ({t} : Set Γ) : Subgroup Γ) : Set Γ) := by
  have hc : Commute g t := hg
  rw [mem_normalizer_iff]
  intro h
  simp only [mem_centralizer_singleton_iff]
  constructor
  · intro hh
    have : Commute (g * h * g⁻¹) t := (hc.mul_left (show Commute h t from hh)).mul_left hc.inv_left
    exact this
  · intro hh
    have h1 : Commute (g * h * g⁻¹) t := hh
    have h2 : Commute (g⁻¹ * (g * h * g⁻¹) * g) t := (hc.inv_left.mul_left h1).mul_left hc
    have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rw [e] at h2
    exact h2

end

section

open scoped Pointwise
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
theorem normalizer_le_centralizer_normalizer (D : Subgroup G) :
    Subgroup.normalizer (D : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (D : Set G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  simp only [Subgroup.mem_centralizer_iff]
  constructor
  · intro hh d hd
    have hd' : g⁻¹ * d * g ∈ D := (Subgroup.mem_normalizer_iff''.mp hg d).mp hd
    have := hh _ hd'
    calc
      d * (g * h * g⁻¹) = g * (g⁻¹ * d * g * h) * g⁻¹ := by group
      _ = g * (h * (g⁻¹ * d * g)) * g⁻¹ := by rw [this]
      _ = g * h * g⁻¹ * d := by group
  · intro hh d hd
    have hd' : g * d * g⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hg d).mp hd
    have := hh _ hd'
    calc
      d * h = g⁻¹ * ((g * d * g⁻¹) * (g * h * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * h * g⁻¹) * (g * d * g⁻¹)) * g := by rw [this]
      _ = h * d := by group

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_centralizer_of_comm {S T : Subgroup G} (h : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) :
    S ≤ Subgroup.centralizer (T : Set G) :=
  fun s hs => Subgroup.mem_centralizer_iff.2 fun t ht => (h s hs t ht).symm

end

section

open scoped Pointwise
variable {G : Type} {X : Type} [Group G] [Group X] {α : G →* X}

theorem map_mem_centralizer_map {K : Subgroup G} {g : G}
    (h : g ∈ Subgroup.centralizer (K : Set G)) :
    α g ∈ Subgroup.centralizer ((K.map α : Subgroup X) : Set X) := by
  rw [Subgroup.mem_centralizer_iff] at h ⊢
  rintro _ ⟨k, hk, rfl⟩
  rw [← map_mul, ← map_mul, h k hk]

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ]

theorem normalizerMonoidHom_eq_one_iff_mem_centralizer (V : Subgroup Γ) (y : Subgroup.normalizer (V : Set Γ)) :
    V.normalizerMonoidHom y = 1 ↔ (y : Γ) ∈ Subgroup.centralizer (V : Set Γ) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker]
  rfl

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_left_mem {H E : Subgroup G} (hEn : H ≤ normalizer (E : Set G))
    {h : G} (hh : h ∈ H) {e : G} (he : e ∈ E) : ⁅h, e⁆ ∈ E := by
  rw [commutatorElement_def]
  exact E.mul_mem ((Subgroup.mem_normalizer_iff.1 (hEn hh) e).1 he) (E.inv_mem he)

end

section

open scoped Pointwise commutatorElement
variable {X : Type*} [Group X] {a : X} {b : X}

theorem commutatorElement_inv_left_eq (h : ⁅a, b⁆ * a = a * ⁅a, b⁆) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have h' : ⁅a, b⁆⁻¹ * a = a * ⁅a, b⁆⁻¹ := (Commute.inv_left (show Commute ⁅a, b⁆ a from h)).eq
  calc ⁅a⁻¹, b⁆ = a⁻¹ * ⁅a, b⁆⁻¹ * a := by
        simp only [commutatorElement_def]
        group
    _ = ⁅a, b⁆⁻¹ := by rw [mul_assoc, h', inv_mul_cancel_left]

end

section

open scoped commutatorElement
open Subgroup
variable {E : Type} [Group E]

theorem commutatorElement_center_mul_left {c : E} (hc : c ∈ center E) (a y : E) :
    ⁅c * a, y⁆ = ⁅a, y⁆ := by
  have h := mem_center_iff.mp hc
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have e : c * a * y * (a⁻¹ * c⁻¹) = a * y * a⁻¹ := by
    calc c * a * y * (a⁻¹ * c⁻¹) = c * (a * y * a⁻¹) * c⁻¹ := by group
      _ = (a * y * a⁻¹) * c * c⁻¹ := by rw [← h (a * y * a⁻¹)]
      _ = a * y * a⁻¹ := by group
  rw [e]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem comm_mem_normal {N : Subgroup G} (hN : N.Normal) {x : G} (hx : x ∈ N) (g : G) :
    ⁅x, g⁆ ∈ N := by
  have e : ⁅x, g⁆ = x * (g * x⁻¹ * g⁻¹) := by simp only [commutatorElement_def]; group
  rw [e]
  exact N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) g)

theorem commutatorElement_pow_pow_of_mem_center {x y : G} (h : ⁅x, y⁆ ∈ center G) (a b : ℕ) :
    ⁅x ^ a, y ^ b⁆ = ⁅x, y⁆ ^ (a * b) := by
  have hc : ∀ g : G, Commute g ⁅x, y⁆ := fun g => ((mem_center_iff.mp h) g)
  have h1 : ⁅x ^ a, y⁆ = ⁅x, y⁆ ^ a := ((hc x).commutatorElement_pow_left a).symm
  have h2 : Commute y ⁅x ^ a, y⁆ := by rw [h1]; exact (hc y).pow_right a
  rw [← (h2.commutatorElement_pow_right b), h1, pow_mul]

theorem conj_mem_centralizer_of_mem_normalizer614 {x n c : G}
    (hn : n ∈ normalizer ((zpowers x : Subgroup G) : Set G))
    (hc : c ∈ centralizer ({x} : Set G)) : n * c * n⁻¹ ∈ centralizer ({x} : Set G) := by
  rw [mem_centralizer_singleton_iff] at hc ⊢
  have hy : n⁻¹ * x * n ∈ zpowers x := by
    have := (mem_normalizer_iff.mp (inv_mem hn) x).mp (mem_zpowers x)
    simpa using this
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hy
  have hcy : c * (n⁻¹ * x * n) = n⁻¹ * x * n * c := by
    rw [← hk]
    exact (Commute.zpow_right (show Commute c x from hc) k).eq
  calc n * c * n⁻¹ * x = n * (c * (n⁻¹ * x * n)) * n⁻¹ := by group
    _ = n * (n⁻¹ * x * n * c) * n⁻¹ := by rw [hcy]
    _ = x * (n * c * n⁻¹) := by group

theorem conj_of_centralizes {C : Subgroup G} {y c : G} (hy : y ∈ centralizer (C : Set G))
    (hc : c ∈ C) : y * c * y⁻¹ = c := by
  rw [← mem_centralizer_iff.1 hy c hc, mul_inv_cancel_right]

theorem mem_center_iff_mem_centralizer {B : Subgroup G} (x : B) :
    x ∈ center B ↔ (x : G) ∈ centralizer (B : Set G) := by
  rw [mem_center_iff, mem_centralizer_iff]
  constructor
  · intro h b hb
    exact congrArg Subtype.val (h ⟨b, hb⟩)
  · intro h b
    exact Subtype.ext (h b b.2)

theorem mem_centralizer_of_le_centralizer_singleton {H : Subgroup G} {a : G} (h : H ≤ centralizer {a}) :
    a ∈ centralizer (H : Set G) :=
  mem_centralizer_iff.2 fun _ hx => mem_centralizer_singleton_iff.1 (h hx)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} [Finite G]

omit [Finite G] in
theorem coe_commutatorElement {K : Subgroup ↥H} (g h : ↥K) :
    ((⁅g, h⁆ : ↥K) : ↥H) = ⁅(g : ↥H), (h : ↥H)⁆ := by
  simp [commutatorElement_def]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem cenConj_nonempty {z x : G} (c : G) (hc : c * z * c⁻¹ = x) :
    Nonempty (↥(centralizer ({z} : Set G)) ≃* ↥(centralizer ({x} : Set G))) := by
  have hmem : ∀ g : G, g ∈ centralizer ({z} : Set G) → c * g * c⁻¹ ∈ centralizer ({x} : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    rw [← hc]
    calc c * g * c⁻¹ * (c * z * c⁻¹) = c * (g * z) * c⁻¹ := by group
      _ = c * (z * g) * c⁻¹ := by rw [hg]
      _ = c * z * c⁻¹ * (c * g * c⁻¹) := by group
  have hmem' : ∀ g : G, g ∈ centralizer ({x} : Set G) → c⁻¹ * g * c ∈ centralizer ({z} : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    rw [← hc] at hg
    have : g * (c * z * c⁻¹) = (c * z * c⁻¹) * g := hg
    calc c⁻¹ * g * c * z = c⁻¹ * (g * (c * z * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * z * c⁻¹) * g) * c := by rw [this]
      _ = z * (c⁻¹ * g * c) := by group
  exact ⟨{ toFun := fun g => ⟨c * g * c⁻¹, hmem g g.2⟩
           invFun := fun g => ⟨c⁻¹ * g * c, hmem' g g.2⟩
           left_inv := fun g => Subtype.ext (by simp [mul_assoc])
           right_inv := fun g => Subtype.ext (by simp [mul_assoc])
           map_mul' := fun g h => Subtype.ext (by simp [mul_assoc]) }⟩

theorem centralizer_subgroupOf_of_le {D T : Subgroup G} (hTD : T ≤ D) :
    centralizer ((T.subgroupOf D : Subgroup ↥D) : Set ↥D) =
      (centralizer (T : Set G)).subgroupOf D := by
  ext z
  simp only [mem_centralizer_iff, Subgroup.mem_subgroupOf]
  constructor
  · intro h t ht
    exact congrArg Subtype.val (h ⟨t, hTD ht⟩ ht)
  · intro h t ht
    exact Subtype.ext (h t ht)

theorem comm_mem_of_normal {A B : Subgroup G} (hA : B ≤ normalizer (A : Set G))
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) : ⁅a, b⁆ ∈ A := by
  have h1 : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by rw [commutatorElement_def]; group
  rw [h1]
  exact A.mul_mem ha ((mem_normalizer_iff.mp (hA hb) a⁻¹).mp (A.inv_mem ha))

theorem comm_prod {D₁ D₂ : Subgroup G} (hc : ∀ x ∈ D₁, ∀ y ∈ D₂, x * y = y * x)
    {a a' b b' : G} (ha : a ∈ D₁) (ha' : a' ∈ D₁) (hb : b ∈ D₂) (hb' : b' ∈ D₂) :
    ⁅a * b, a' * b'⁆ = ⁅a, a'⁆ * ⁅b, b'⁆ := by
  let f : D₁ × D₂ →* G := D₁.subtype.noncommCoprod D₂.subtype (fun p q => hc _ p.2 _ q.2)
  have h := map_commutatorElement f ((⟨a, ha⟩ : D₁), (⟨b, hb⟩ : D₂))
    ((⟨a', ha'⟩ : D₁), (⟨b', hb'⟩ : D₂))
  have e : f ⁅((⟨a, ha⟩ : D₁), (⟨b, hb⟩ : D₂)), ((⟨a', ha'⟩ : D₁), (⟨b', hb'⟩ : D₂))⁆ =
      ⁅a, a'⁆ * ⁅b, b'⁆ := rfl
  have e' : ⁅f ((⟨a, ha⟩ : D₁), (⟨b, hb⟩ : D₂)), f ((⟨a', ha'⟩ : D₁), (⟨b', hb'⟩ : D₂))⁆ =
      ⁅a * b, a' * b'⁆ := rfl
  rw [e, e'] at h
  exact h.symm

theorem commutator_mem_centralizer_of_cyclic {H : Subgroup G} (hH : IsCyclic ↥H) {m₁ m₂ : G}
    (h₁ : m₁ ∈ normalizer (H : Set G)) (h₂ : m₂ ∈ normalizer (H : Set G)) :
    ⁅m₁, m₂⁆ ∈ centralizer (H : Set G) := by
  let _ : CommGroup (MulAut ↥H) :=
    (IsCyclic.mulAutMulEquiv ↥H).toMonoidHom.commGroupOfInjective
      (IsCyclic.mulAutMulEquiv ↥H).injective
  let a : ↥(normalizer (H : Set G)) := ⟨m₁, h₁⟩
  let b : ↥(normalizer (H : Set G)) := ⟨m₂, h₂⟩
  have h1 : ⁅a, b⁆ ∈ H.normalizerMonoidHom.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at h1
  exact h1

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mem_of_normalizer {L : Subgroup G} {p z : G} (hp : p ∈ L)
    (hz : z ∈ normalizer (L : Set G)) : ⁅p, z⁆ ∈ L := by
  have e : ⁅p, z⁆ = p * (z * p⁻¹ * z⁻¹) := by rw [commutatorElement_def]; group
  rw [e]
  exact mul_mem hp ((mem_normalizer_iff.mp hz p⁻¹).mp (inv_mem hp))

omit [Finite G] in
theorem mem_centralizer_of_le_centralizer {x : G} {H : Subgroup G}
    (h : H ≤ centralizer ({x} : Set G)) : x ∈ centralizer (H : Set G) :=
  mem_centralizer_iff.2 fun _ hg => mem_centralizer_singleton_iff.1 (h hg)

omit [Finite G] in
theorem mem_centralizer_self (v : G) : v ∈ centralizer ({v} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.2 rfl

omit [Finite G] in
theorem mem_of_conj_conj {N : Subgroup G} {y : G} (hy : centralizer ({y} : Set G) ≤ N) {t : G}
    {c d g : G} (hcN : c ∈ N) (hdN : d ∈ N) (hc : c * y * c⁻¹ = t)
    (hd : d * y * d⁻¹ = g⁻¹ * t * g) : g ∈ N := by
  have hm : d⁻¹ * g⁻¹ * c ∈ centralizer ({y} : Set G) := by
    rw [mem_centralizer_singleton_iff]
    calc d⁻¹ * g⁻¹ * c * y = (d⁻¹ * g⁻¹ * c * y * c⁻¹ * g * d) * (d⁻¹ * g⁻¹ * c) := by group
      _ = (d⁻¹ * (g⁻¹ * (c * y * c⁻¹) * g) * d) * (d⁻¹ * g⁻¹ * c) := by group
      _ = (d⁻¹ * (g⁻¹ * t * g) * d) * (d⁻¹ * g⁻¹ * c) := by rw [hc]
      _ = (d⁻¹ * (d * y * d⁻¹) * d) * (d⁻¹ * g⁻¹ * c) := by rw [hd]
      _ = y * (d⁻¹ * g⁻¹ * c) := by group
  have h2 := hy hm
  have : g = c * (d⁻¹ * g⁻¹ * c)⁻¹ * d⁻¹ := by group
  rw [this]
  exact N.mul_mem (N.mul_mem hcN (N.inv_mem h2)) (N.inv_mem hdN)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {z₁ : G}

omit [Finite G] in
theorem commutatorElement_mem_centralizer {a b : G} (ha : a ∈ Subgroup.centralizer ({z₁} : Set G))
    (hb : b ∈ Subgroup.centralizer ({z₁} : Set G)) :
    ⁅a, b⁆ ∈ Subgroup.centralizer ({z₁} : Set G) := by
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha))
    (Subgroup.inv_mem _ hb)

end

section

open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H]

theorem mem_centralizer_of_le {K : Subgroup H} {b : H}
    (h : K ≤ centralizer ({b} : Set H)) : b ∈ centralizer (K : Set H) := by
  rw [mem_centralizer_iff]
  intro k hk
  exact (mem_centralizer_iff.1 (h hk) b rfl).symm

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type*} [Group K]

theorem commutatorElement_mul_center {d d' z z' : K} (hz : z ∈ center K) (hz' : z' ∈ center K) :
    ⁅d * z, d' * z'⁆ = ⁅d, d'⁆ := by
  have h1 : Commute z (d' * z') := (mem_center_iff.1 hz _).symm
  have h2 : Commute d z' := mem_center_iff.1 hz' _
  rw [commutatorElement_mul_left_eq_conj_mul, h1.commutator_eq,
    commutatorElement_mul_right_eq_mul_conj, h2.commutator_eq]
  simp

end

section

open scoped commutatorElement
open Subgroup
variable {L : Type*} [Group L]

theorem commutatorElement_inv_left_of_mem_center {x y : L} (h : ⁅x, y⁆ ∈ center L) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  have hc := mem_center_iff.mp (inv_mem h) x
  calc ⁅x⁻¹, y⁆ = x⁻¹ * (⁅x, y⁆⁻¹ * x) := by simp only [commutatorElement_def]; group
    _ = ⁅x, y⁆⁻¹ := by rw [← hc, inv_mul_cancel_left]

end

section

open scoped commutatorElement
open Subgroup
variable {P : Type*} [Group P]

theorem center_comm {C : Subgroup P} {x y : P} (hx : x ∈ C ⊓ centralizer (C : Set P))
    (hy : y ∈ C ⊓ centralizer (C : Set P)) : x * y = y * x :=
  mem_centralizer_iff.1 hy.2 x hx.1

theorem commutatorElement_inv_right_of_mem_center {w c : P} (h : ⁅w, c⁆ ∈ center P) :
    ⁅w, c⁻¹⁆ = ⁅w, c⁆⁻¹ := by
  have h' : ⁅c, w⁆ ∈ center P := by
    rw [← commutatorElement_inv]
    exact inv_mem h
  rw [commutatorElement_inv_right, mem_center_iff.1 h' c⁻¹, inv_mul_cancel_right,
    commutatorElement_inv]

end

section

open scoped commutatorElement
open Subgroup
variable {P : Type} [Group P]

theorem map_centralizer_aut (φ : MulAut P) (S : Subgroup P) :
    (centralizer (S : Set P)).map φ.toMonoidHom =
      centralizer ((S.map φ.toMonoidHom) : Set P) := by
  refine le_antisymm (map_centralizer_le_centralizer_image _ _) ?_
  intro x hx
  refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
  rw [SetLike.mem_coe, mem_centralizer_iff]
  intro s hs
  have h := mem_centralizer_iff.mp hx (φ s) ⟨s, hs, rfl⟩
  apply φ.injective
  rw [map_mul, map_mul, φ.apply_symm_apply]
  exact h

end

section

open scoped commutatorElement
open Subgroup
variable {Q : Type} [Group Q]

theorem commutatorElement_central_mul_right {w : Q} (hw : w ∈ Subgroup.center Q) (a b : Q) :
    ⁅a, w * b⁆ = ⁅a, b⁆ := by
  have hwX : ∀ X : Q, X * w = w * X := fun X => Subgroup.mem_center_iff.mp hw X
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (w * b) * a⁻¹ * (w * b)⁻¹ = a * w * (b * a⁻¹ * b⁻¹ * w⁻¹) := by group
    _ = w * a * (b * a⁻¹ * b⁻¹ * w⁻¹) := by rw [hwX a]
    _ = w * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [← hwX (a * b * a⁻¹ * b⁻¹)]; group

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X]

theorem comm_comm_eq_one_of_mem_center {a b t : X} (ha : ⁅a, t⁆ ∈ Subgroup.center X)
    (hb : ⁅b, t⁆ ∈ Subgroup.center X) : ⁅⁅a, b⁆, t⁆ = 1 := by
  set c := ⁅a, t⁆ with hc
  set d := ⁅b, t⁆ with hd
  have hcc : ∀ x : X, c * x = x * c := fun x => (Subgroup.mem_center_iff.mp ha x).symm
  have hdc : ∀ x : X, d * x = x * d := fun x => (Subgroup.mem_center_iff.mp hb x).symm
  have E1 : a * t = c * t * a := by
    rw [hc, commutatorElement_def]; group
  have E2 : b * t = d * t * b := by
    rw [hd, commutatorElement_def]; group
  have hci : c⁻¹ ∈ Subgroup.center X := inv_mem ha
  have hdi : d⁻¹ ∈ Subgroup.center X := inv_mem hb
  have E1' : a⁻¹ * t = c⁻¹ * t * a⁻¹ := by
    have : a⁻¹ * (c * t) = t * a⁻¹ := by
      calc a⁻¹ * (c * t) = a⁻¹ * (c * t * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * t) * a⁻¹ := by rw [E1]
        _ = t * a⁻¹ := by group
    have h2 : c * (a⁻¹ * t) = t * a⁻¹ := by rw [← this, ← mul_assoc, ← mul_assoc, hcc a⁻¹]
    calc a⁻¹ * t = c⁻¹ * (c * (a⁻¹ * t)) := by group
      _ = c⁻¹ * (t * a⁻¹) := by rw [h2]
      _ = c⁻¹ * t * a⁻¹ := by group
  have E2' : b⁻¹ * t = d⁻¹ * t * b⁻¹ := by
    have : b⁻¹ * (d * t) = t * b⁻¹ := by
      calc b⁻¹ * (d * t) = b⁻¹ * (d * t * b) * b⁻¹ := by group
        _ = b⁻¹ * (b * t) * b⁻¹ := by rw [E2]
        _ = t * b⁻¹ := by group
    have h2 : d * (b⁻¹ * t) = t * b⁻¹ := by rw [← this, ← mul_assoc, ← mul_assoc, hdc b⁻¹]
    calc b⁻¹ * t = d⁻¹ * (d * (b⁻¹ * t)) := by group
      _ = d⁻¹ * (t * b⁻¹) := by rw [h2]
      _ = d⁻¹ * t * b⁻¹ := by group
  have hmv : ∀ (z : X), z ∈ Subgroup.center X → ∀ p q : X, p * (z * q) = z * (p * q) := by
    intro z hz p q
    rw [← mul_assoc, ← mul_assoc, (Subgroup.mem_center_iff.mp hz p)]
  rw [commutatorElement_eq_one_iff_mul_comm]
  calc ⁅a, b⁆ * t = a * (b * (a⁻¹ * (b⁻¹ * t))) := by rw [commutatorElement_def]; group
    _ = a * (b * (a⁻¹ * (d⁻¹ * (t * b⁻¹)))) := by rw [E2', mul_assoc]
    _ = d⁻¹ * (a * (b * (a⁻¹ * (t * b⁻¹)))) := by
      rw [hmv d⁻¹ hdi a⁻¹ _, hmv d⁻¹ hdi b _, hmv d⁻¹ hdi a _]
    _ = d⁻¹ * (a * (b * ((a⁻¹ * t) * b⁻¹))) := by group
    _ = d⁻¹ * (a * (b * ((c⁻¹ * t * a⁻¹) * b⁻¹))) := by rw [E1']
    _ = d⁻¹ * (a * (b * (c⁻¹ * (t * a⁻¹ * b⁻¹)))) := by group
    _ = d⁻¹ * (c⁻¹ * (a * (b * (t * a⁻¹ * b⁻¹)))) := by
      rw [hmv c⁻¹ hci b _, hmv c⁻¹ hci a _]
    _ = d⁻¹ * (c⁻¹ * (a * ((b * t) * a⁻¹ * b⁻¹))) := by group
    _ = d⁻¹ * (c⁻¹ * (a * ((d * t * b) * a⁻¹ * b⁻¹))) := by rw [E2]
    _ = d⁻¹ * (c⁻¹ * (a * (d * (t * b * a⁻¹ * b⁻¹)))) := by group
    _ = d⁻¹ * (c⁻¹ * (d * (a * (t * b * a⁻¹ * b⁻¹)))) := by rw [hmv d hb a _]
    _ = c⁻¹ * (d⁻¹ * (d * (a * (t * b * a⁻¹ * b⁻¹)))) := by rw [hmv c⁻¹ hci d⁻¹ _]
    _ = c⁻¹ * (a * (t * b * a⁻¹ * b⁻¹)) := by rw [inv_mul_cancel_left]
    _ = c⁻¹ * ((a * t) * (b * a⁻¹ * b⁻¹)) := by group
    _ = c⁻¹ * ((c * t * a) * (b * a⁻¹ * b⁻¹)) := by rw [E1]
    _ = t * ⁅a, b⁆ := by rw [commutatorElement_def]; group

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem fdata_conj_mem_centralizer {S : Subgroup X} {t : X}
    (ht : t ∈ normalizer (S : Set X)) : ∀ x ∈ centralizer (S : Set X), t * x * t⁻¹ ∈ centralizer (S : Set X) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro h hh
  have hn : t⁻¹ * h * t ∈ S := by
    have := (Subgroup.mem_normalizer_iff.1 ht (t⁻¹ * h * t)).2
    apply this
    simpa [mul_assoc] using hh
  have h1 := hx _ hn
  calc h * (t * x * t⁻¹) = t * ((t⁻¹ * h * t) * x) * t⁻¹ := by group
    _ = t * (x * (t⁻¹ * h * t)) * t⁻¹ := by rw [h1]
    _ = t * x * t⁻¹ * h := by group

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X] {L : Subgroup X}

omit [Finite X] in
theorem centralizer_normal_of_normal (hL : L.Normal) : (centralizer (L : Set X)).Normal :=
  inferInstance

end

section

open scoped commutatorElement
open Subgroup
variable {Ω : Type} [Group Ω]

theorem le_normalizer_inf_centralizer_c118 {W K H : Subgroup Ω}
    (hW : H ≤ Subgroup.normalizer (W : Set Ω)) (hK : H ≤ Subgroup.normalizer (K : Set Ω)) :
    H ≤ Subgroup.normalizer ((W ⊓ Subgroup.centralizer (K : Set Ω) : Subgroup Ω) : Set Ω) := by
  have key : ∀ x ∈ H, ∀ y ∈ W ⊓ Subgroup.centralizer (K : Set Ω),
      x * y * x⁻¹ ∈ W ⊓ Subgroup.centralizer (K : Set Ω) := by
    intro x hx y hy
    refine ⟨(Subgroup.mem_normalizer_iff.mp (hW hx) y).mp hy.1, ?_⟩
    show x * y * x⁻¹ ∈ Subgroup.centralizer (K : Set Ω)
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hk' : x⁻¹ * k * x ∈ K := by
      simpa using (Subgroup.mem_normalizer_iff.mp (hK (H.inv_mem hx)) k).mp hk
    have hc := Subgroup.mem_centralizer_iff.mp hy.2 _ hk'
    calc k * (x * y * x⁻¹) = x * ((x⁻¹ * k * x) * y) * x⁻¹ := by group
      _ = x * (y * (x⁻¹ * k * x)) * x⁻¹ := by rw [hc]
      _ = x * y * x⁻¹ * k := by group
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  exact ⟨key x hx y, fun hy => by simpa [mul_assoc] using key x⁻¹ (H.inv_mem hx) _ hy⟩

end

section

open scoped commutatorElement
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem comm_mul_l {c n β : G} :
    ⁅c * n, β⁆ = c * ⁅n, β⁆ * c⁻¹ * ⁅c, β⁆ := by
  simp only [commutatorElement_def]; group

end

section

open scoped commutatorElement
variable {D : Type*} [Group D]

theorem commutatorElement_inv_right' (x y : D) : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y := by
  simp only [commutatorElement_def]; group

theorem conj_commutatorElement_eq (g x y : D) : g * ⁅x, y⁆ * g⁻¹ = ⁅g * x * g⁻¹, g * y * g⁻¹⁆ := by
  simp only [commutatorElement_def]; group

end

section

open scoped commutatorElement
variable {E : Type*} [Group E]

theorem commutatorElement_mul_left_of_mem_center {a b c : E} (h : ⁅b, c⁆ ∈ Subgroup.center E) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have e : ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e, (Subgroup.mem_center_iff.1 h) a, mul_assoc ⁅b, c⁆, mul_inv_cancel, mul_one]
  exact ((Subgroup.mem_center_iff.1 h) ⁅a, c⁆).symm

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem comm_eq_one_of {y w : G} (h : y * w = w * y) : ⁅y, w⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr h

theorem commutator_inv_right_of_commute {g h : G} (hc : Commute ⁅g, h⁆ h) :
    ⁅g, h⁻¹⁆ = ⁅g, h⁆⁻¹ := by
  have e : ⁅g, h⁻¹⁆ = h⁻¹ * ⁅g, h⁆⁻¹ * h := by
    simp only [commutatorElement_def]; group
  rw [e, mul_assoc, (hc.inv_left).eq, ← mul_assoc, inv_mul_cancel, one_mul]

theorem inverted_commutator {t : G} (ht : t * t = 1) (c : G) :
    t * ⁅c, t⁆ * t⁻¹ = ⁅c, t⁆⁻¹ := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  rw [commutatorElement_def, htinv]
  calc t * (c * t * c⁻¹ * t) * t = t * c * t * c⁻¹ * (t * t) := by group
    _ = t * c * t * c⁻¹ := by rw [ht, mul_one]
    _ = t⁻¹ * c * t⁻¹ * c⁻¹ := by rw [htinv]
    _ = (c * t * c⁻¹ * t)⁻¹ := by group

theorem rpp_comm_inv_right {x : G} (hx : x * x = 1) (r : G) :
    ⁅x, r⁻¹⁆ = x * (r⁻¹ * x * r) := by
  rw [commutatorElement_def, inv_eq_of_mul_eq_one_left hx]
  group

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] (K : Subgroup G)

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {K : Subgroup G}

theorem normalizerMonoidHom_conj (k : K) :
    K.normalizerMonoidHom ⟨k, Subgroup.le_normalizer k.2⟩ = MulAut.conj k := by
  ext x
  rfl

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {S : Subgroup G}

end

section

open scoped commutatorElement
variable {G : Type*} {X : Type*} [Group G] [Group X] (θ : G →* X)

theorem commutator_mem_ker {a b : G} (h : Commute (θ a) (θ b)) : ⁅a, b⁆ ∈ θ.ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact h

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem cmE_mul_right (q w w' : G) : ⁅q, w * w'⁆ = ⁅q, w⁆ * (w * ⁅q, w'⁆ * w⁻¹) := by
  simp only [commutatorElement_def]; group

theorem comm_conj_conj (l x y : G) : ⁅l * x * l⁻¹, l * y * l⁻¹⁆ = l * ⁅x, y⁆ * l⁻¹ := by
  simp only [commutatorElement_def]
  group

theorem comm_inv_eq' (q y : G) :
    q * y * q⁻¹ * y⁻¹ = ⁅y, q⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

theorem comm_inv_left_eq (q v : G) : ⁅q⁻¹, v⁆ = q⁻¹ * ⁅q, v⁆⁻¹ * q := by
  simp only [commutatorElement_def]
  group

theorem commutatorElement_mul_left' (q q' w : G) : ⁅q * q', w⁆ = q * ⁅q', w⁆ * q⁻¹ * ⁅q, w⁆ := by
  simp only [commutatorElement_def]; group

theorem commutator_coe {X : Subgroup G} (a b : ↥X) :
    ((⁅a, b⁆ : ↥X) : G) = ⁅(a : G), (b : G)⁆ :=
  rfl

set_option linter.unusedSectionVars false in
theorem commutator_mul_central_left {a b c : G} (hc : c ∈ Subgroup.center G) :
    ⁅a * c, b⁆ = ⁅a, b⁆ := by
  have h : c * b * c⁻¹ = b := mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp hc b).symm
  rw [commutatorElement_def, commutatorElement_def]
  calc a * c * b * (a * c)⁻¹ * b⁻¹ = a * (c * b * c⁻¹) * a⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h]

theorem conj_commutator_eq_inv {x : G} (hx : x * x = 1) (e : G) :
    x * ⁅x, e⁆ * x⁻¹ = ⁅x, e⁆⁻¹ := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  simp only [commutatorElement_def, hxi, mul_inv_rev, inv_inv, mul_assoc]
  calc x * (x * (e * (x * (e⁻¹ * x)))) = (x * x) * (e * (x * (e⁻¹ * x))) := by group
    _ = e * (x * (e⁻¹ * x)) := by rw [hx, one_mul]

theorem le_normalizer_center {K₀ D : Subgroup G} (hD : D ≤ Subgroup.normalizer (K₀ : Set G)) :
    D ≤ Subgroup.normalizer ((K₀ ⊓ Subgroup.centralizer (K₀ : Set G) : Subgroup G) : Set G) := by
  intro g hg
  have hgK : g ∈ Subgroup.normalizer (K₀ : Set G) := hD hg
  have hgC : g ∈ Subgroup.normalizer
      ((Subgroup.centralizer (K₀ : Set G) : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro z
    have one : ∀ g : G, g ∈ Subgroup.normalizer (K₀ : Set G) → ∀ z : G,
        z ∈ Subgroup.centralizer (K₀ : Set G) →
          g * z * g⁻¹ ∈ Subgroup.centralizer (K₀ : Set G) := by
      intro g hg z hz
      rw [Subgroup.mem_centralizer_iff] at hz ⊢
      intro k hk
      have hk' : g⁻¹ * k * g ∈ K₀ := by
        have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) k).mp hk
        simpa using this
      have := hz _ hk'
      calc k * (g * z * g⁻¹) = g * ((g⁻¹ * k * g) * z) * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * k * g)) * g⁻¹ := by rw [this]
        _ = g * z * g⁻¹ * k := by group
    refine ⟨fun hz => one g hgK z hz, fun hz => ?_⟩
    have := one g⁻¹ (Subgroup.inv_mem _ hgK) _ hz
    simpa [mul_assoc] using this
  exact Subgroup.inf_normalizer_le_normalizer_inf ⟨hgK, hgC⟩

theorem le_normalizer_of_le_centralizer_ch615 {A H : Subgroup G}
    (h : A ≤ Subgroup.centralizer (H : Set G)) : A ≤ Subgroup.normalizer (H : Set G) :=
  h.trans (Subgroup.centralizer_le_normalizer _)

set_option linter.unusedSectionVars false in
theorem mem_centralizer_closure_pair {x y c : G} (hx : x * c = c * x) (hy : y * c = c * y) :
    c ∈ Subgroup.centralizer ((Subgroup.closure ({x, y} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro e he
  have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({c} : Set G) := by
    rw [Subgroup.closure_le]
    intro v hv
    rcases hv with rfl | rfl
    · exact Subgroup.mem_centralizer_singleton_iff.mpr hx
    · exact Subgroup.mem_centralizer_singleton_iff.mpr hy
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle he)

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_inf_normal {S L : Subgroup G} (hSN : S ≤ Subgroup.normalizer (L : Set G)) :
    ((S ⊓ Subgroup.centralizer (L : Set G)).subgroupOf S).Normal := by
  refine ⟨fun n hn s => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  refine ⟨S.mul_mem (S.mul_mem s.2 hn.1) (S.inv_mem s.2), Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro l hl
  have hl' : (s : G)⁻¹ * l * (s : G) ∈ L := by
    have := (Subgroup.mem_normalizer_iff.mp (inv_mem (hSN s.2)) l).mp hl
    simpa using this
  have hc := Subgroup.mem_centralizer_iff.mp hn.2 _ hl'
  calc l * ((s : G) * n * (s : G)⁻¹) = (s : G) * (((s : G)⁻¹ * l * (s : G)) * n) * (s : G)⁻¹ := by
        group
    _ = (s : G) * (n * ((s : G)⁻¹ * l * (s : G))) * (s : G)⁻¹ := by rw [hc]
    _ = ((s : G) * n * (s : G)⁻¹) * l := by group

omit [Finite G] in
theorem centralizer_singleton_eq_of_zpowers_eq {x y : G}
    (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer ({y} : Set G) := by
  rw [← Subgroup.centralizer_closure, ← Subgroup.zpowers_eq_closure, h,
    Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

omit [Finite G] in
theorem comm_mem_inf {A B : Subgroup G} (hA : A ≤ Subgroup.normalizer (B : Set G))
    (hB : B ≤ Subgroup.normalizer (A : Set G)) {g b : G} (hg : g ∈ A) (hb : b ∈ B) :
    ⁅g, b⁆ ∈ A ⊓ B := by
  refine ⟨?_, ?_⟩
  · have e : ⁅g, b⁆ = g * (b * g⁻¹ * b⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact A.mul_mem hg ((Subgroup.mem_normalizer_iff.mp (hB hb) g⁻¹).mp (A.inv_mem hg))
  · exact B.mul_mem ((Subgroup.mem_normalizer_iff.mp (hA hg) b).mp hb) (B.inv_mem hb)

omit [Finite G] in
theorem conj_comm_eq (q v u : G) : q * ⁅v, u⁆ * q⁻¹ = ⁅q * v * q⁻¹, q * u * q⁻¹⁆ := by
  simp only [commutatorElement_def]; group

omit [Finite G] in
theorem conj_eq_of_mem_centralizer' {g : G} {K : Subgroup G}
    (h : g ∈ Subgroup.centralizer (K : Set G)) {y : G} (hy : y ∈ K) : g * y * g⁻¹ = y := by
  have := Subgroup.mem_centralizer_iff.mp h y hy
  rw [mul_inv_eq_iff_eq_mul]
  exact this.symm

omit [Finite G] in
theorem inf_centralizer_normal {A N : Subgroup G} (hAN : A ≤ Subgroup.normalizer (N : Set G)) :
    ∀ g ∈ A, ∀ n ∈ A ⊓ Subgroup.centralizer (N : Set G),
      g * n * g⁻¹ ∈ A ⊓ Subgroup.centralizer (N : Set G) := by
  rintro g hg n ⟨hnA, hnC⟩
  refine ⟨A.mul_mem (A.mul_mem hg hnA) (A.inv_mem hg), ?_⟩
  change n ∈ Subgroup.centralizer (N : Set G) at hnC
  show g * n * g⁻¹ ∈ Subgroup.centralizer (N : Set G)
  rw [Subgroup.mem_centralizer_iff] at hnC ⊢
  intro b hb
  have hb' : g⁻¹ * b * g⁻¹⁻¹ ∈ N :=
    (Subgroup.mem_normalizer_iff.1 (hAN (A.inv_mem hg)) b).1 hb
  have hcomm := hnC _ hb'
  calc b * (g * n * g⁻¹) = g * ((g⁻¹ * b * g⁻¹⁻¹) * n) * g⁻¹ := by group
    _ = g * (n * (g⁻¹ * b * g⁻¹⁻¹)) * g⁻¹ := by rw [hcomm]
    _ = g * n * g⁻¹ * b := by group

omit [Finite G] in
theorem le_normalizer_of_inner {L J : Subgroup G}
    (hinn : ∀ ℓ ∈ L, ∃ j ∈ J, j⁻¹ * ℓ ∈ Subgroup.centralizer (J : Set G)) :
    L ≤ Subgroup.normalizer (J : Set G) := by
  intro ℓ hℓ
  obtain ⟨j, hj, hjc⟩ := hinn ℓ hℓ
  have e : ℓ = j * (j⁻¹ * ℓ) := by group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.le_normalizer hj) (Subgroup.centralizer_le_normalizer _ hjc)

omit [Finite G] in
theorem main_map_inf_cent {H L : Subgroup G} (hLH : L ≤ H) {b : G} (hb : b ∈ H) :
    ((L.subgroupOf H) ⊓ Subgroup.centralizer ({(⟨b, hb⟩ : ↥H)} : Set ↥H) : Subgroup ↥H).map H.subtype =
      L ⊓ Subgroup.centralizer ({b} : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyL, hyC⟩ := Subgroup.mem_inf.1 hy
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 hyL, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] at hyC ⊢
    have := congrArg Subtype.val hyC
    simpa using this
  · intro hx
    obtain ⟨hxL, hxC⟩ := Subgroup.mem_inf.1 hx
    refine ⟨⟨x, hLH hxL⟩, ?_, rfl⟩
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.2 hxL, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] at hxC ⊢
    apply Subtype.ext
    simpa using hxC

omit [Finite G] in
theorem mem_normalizer_of_comm_mem {B : Subgroup G} {x : G} (hx : ∀ b ∈ B, ⁅x, b⁆ ∈ B)
    (hx' : ∀ b ∈ B, ⁅x⁻¹, b⁆ ∈ B) : x ∈ Subgroup.normalizer (B : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have e1 : x * y * x⁻¹ = ⁅x, y⁆ * y := by simp [commutatorElement_def]
  constructor
  · intro hy
    rw [e1]
    exact B.mul_mem (hx y hy) hy
  · intro hy
    have e2 : y = ⁅x⁻¹, x * y * x⁻¹⁆ * (x * y * x⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e2]
    exact B.mul_mem (hx' _ hy) hy

omit [Finite G] in
theorem normalizer_le_normalizer_inf_centralizer (Q : Subgroup G) :
    Subgroup.normalizer (Q : Set G) ≤
      Subgroup.normalizer ((Q ⊓ Subgroup.centralizer (Q : Set G) : Subgroup G) : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (Q : Set G), ∀ a ∈ Q ⊓ Subgroup.centralizer (Q : Set G),
      g * a * g⁻¹ ∈ Q ⊓ Subgroup.centralizer (Q : Set G) := by
    intro g hg a ha
    refine ⟨(Subgroup.mem_normalizer_iff.1 hg a).1 ha.1, Subgroup.mem_centralizer_iff.2 (fun h hh => ?_)⟩
    have hh' : g⁻¹ * h * g ∈ Q := by
      have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) h).1 hh
      simpa using this
    have := Subgroup.mem_centralizer_iff.1 ha.2 _ hh'
    calc h * (g * a * g⁻¹) = g * ((g⁻¹ * h * g) * a) * g⁻¹ := by group
      _ = g * (a * (g⁻¹ * h * g)) * g⁻¹ := by rw [this]
      _ = g * a * g⁻¹ * h := by group
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro a
  exact ⟨fun ha => key g hg a ha, fun ha => by
    have := key g⁻¹ (Subgroup.inv_mem _ hg) _ ha
    simpa [mul_assoc] using this⟩

omit [Finite G] in
theorem r5gl_conj_mem_centralizer {S : Set G} {g y : G} (hg : g ∈ Subgroup.centralizer S)
    (hy : y ∈ Subgroup.centralizer S) : g * y * g⁻¹ ∈ Subgroup.centralizer S := by
  refine Subgroup.mem_centralizer_iff.mpr fun s hs => ?_
  have hsg : Commute s g := Subgroup.mem_centralizer_iff.mp hg s hs
  have hsy : Commute s y := Subgroup.mem_centralizer_iff.mp hy s hs
  exact (hsg.mul_right hsy).mul_right hsg.inv_right

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {D : Subgroup G}

omit [Finite G] in
theorem cent_le_cent_of_mem {d : G} (hd : d ∈ D) :
    Subgroup.centralizer (D : Set G) ≤ Subgroup.centralizer ({d} : Set G) :=
  Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hd)

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {Z : Subgroup G} {x : G}

omit [Finite G] in
theorem comm_eq_iff_conj {p z : G} (hxZ : ∀ z ∈ Z, x * z * x⁻¹ = z) (hz : z ∈ Z) :
    ⁅p, x⁆ = z ↔ p * x * p⁻¹ = x * z := by
  have h1 : x * z = z * x := mul_inv_eq_iff_eq_mul.mp (hxZ z hz)
  rw [h1]
  constructor
  · intro h
    rw [← h]
    simp only [commutatorElement_def]
    group
  · intro h
    rw [commutatorElement_def, h]
    group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {U : Subgroup G} {V : Subgroup G}

theorem map_normalizerMonoidHom {x : G} (hxU : x ∈ Subgroup.normalizer (U : Set G))
    (hxV : x ∈ Subgroup.normalizer (V : Set G)) :
    (V.subgroupOf U).map (U.normalizerMonoidHom ⟨x, hxU⟩ : ↥U →* ↥U) = V.subgroupOf U := by
  have hmem : ∀ a : ↥U, (U.normalizerMonoidHom ⟨x, hxU⟩ a : ↥U) ∈ V.subgroupOf U ↔
      a ∈ V.subgroupOf U := by
    intro a
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact (Subgroup.mem_normalizer_iff.mp hxV a).symm
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (hmem b).mpr hb
  · intro ha
    refine ⟨(U.normalizerMonoidHom ⟨x, hxU⟩).symm a, ?_, MulEquiv.apply_symm_apply _ a⟩
    show (U.normalizerMonoidHom ⟨x, hxU⟩).symm a ∈ V.subgroupOf U
    rw [← hmem, MulEquiv.apply_symm_apply]
    exact ha

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem cm_right (hcen : ∀ x y : H, ⁅x, y⁆ ∈ Subgroup.center H) (a b c : H) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have hbc := Subgroup.mem_center_iff.mp (hcen a c) b
  calc ⁅a, b⁆ * b * ⁅a, c⁆ * b⁻¹ = ⁅a, b⁆ * (b * ⁅a, c⁆) * b⁻¹ := by simp only [mul_assoc]
    _ = ⁅a, b⁆ * (⁅a, c⁆ * b) * b⁻¹ := by rw [hbc]
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by group

end

section

open scoped commutatorElement
variable {P : Type*} [Group P]

theorem commutatorElement_mul_right' (a x y : P) : ⁅a, x * y⁆ = ⁅a, x⁆ * (x * ⁅a, y⁆ * x⁻¹) := by
  simp only [commutatorElement_def]; group

end

section

open scoped commutatorElement
variable {P : Type*} [Group P] [Finite P]

omit [Finite P] in
theorem exists_comm_ne_one_of_not_mem {x : P} (hx : x ∉ Subgroup.center P) :
    ∃ y : P, ⁅x, y⁆ ≠ 1 := by
  by_contra h
  push Not at h
  apply hx
  rw [Subgroup.mem_center_iff]
  intro y
  exact ((commutatorElement_eq_one_iff_mul_comm).mp (h y)).symm

end

section

open scoped commutatorElement
variable {Q : Type*} [Group Q]

theorem zpowers_le_centralizer {x y : Q} (hxy : x * y = y * x) :
    Subgroup.zpowers x ≤ Subgroup.centralizer ((Subgroup.zpowers y : Subgroup Q) : Set Q) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ((Commute.zpow_zpow (show Commute x y from hxy) i j).eq).symm

end

section

open scoped commutatorElement
variable {S : Type} [Group S]

theorem mem_centralizer_of_conj {P : Subgroup S} {g x : S}
    (hg : g ∈ Subgroup.normalizer (P : Set S))
    (h : g * x * g⁻¹ ∈ Subgroup.centralizer (P : Set S)) :
    x ∈ Subgroup.centralizer (P : Set S) := by
  refine Subgroup.mem_centralizer_iff.2 fun y hy => ?_
  have h1 := Subgroup.mem_centralizer_iff.1 h (g * y * g⁻¹)
    ((Subgroup.mem_normalizer_iff.1 hg y).1 hy)
  have h2 : g * (y * x) * g⁻¹ = g * (x * y) * g⁻¹ := by
    calc g * (y * x) * g⁻¹ = g * y * g⁻¹ * (g * x * g⁻¹) := by group
      _ = g * x * g⁻¹ * (g * y * g⁻¹) := h1
      _ = g * (x * y) * g⁻¹ := by group
  exact mul_left_cancel (mul_right_cancel h2)

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem commutatorElement_mem_centralizer_of_isCyclic {Z : Subgroup X} [Z.Normal]
    (hZ : IsCyclic Z) (x y : X) : ⁅x, y⁆ ∈ Subgroup.centralizer (Z : Set X) := by
  have hcomm : ∀ σ τ : MulAut Z, σ * τ = τ * σ := by
    intro σ τ
    obtain ⟨m, hm⟩ := MonoidHom.map_cyclic σ.toMonoidHom
    obtain ⟨n, hn⟩ := MonoidHom.map_cyclic τ.toMonoidHom
    have hm' : ∀ g, σ g = g ^ m := hm
    have hn' : ∀ g, τ g = g ^ n := hn
    apply MulEquiv.ext
    intro z
    change σ (τ z) = τ (σ z)
    rw [hm', hn', hn', hm', ← zpow_mul, ← zpow_mul, mul_comm]
  have hker : ⁅x, y⁆ ∈ (MulAut.conjNormal (H := Z)).ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm _ _
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  have h := congrArg (fun σ : MulAut Z => ((σ ⟨z, hz⟩ : Z) : X)) (MonoidHom.mem_ker.mp hker)
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h.symm

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem mem_centralizer_mul_iff_of_mem_centralizer {K : Subgroup X} {a z x : X}
    (hz : z ∈ Subgroup.centralizer (K : Set X)) (hx : x ∈ K) :
    x ∈ Subgroup.centralizer ({z * a} : Set X) ↔ x ∈ Subgroup.centralizer ({a} : Set X) := by
  have hzx : z * x = x * z := (Subgroup.mem_centralizer_iff.1 hz x hx).symm
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h1 : z * (x * a) = z * (a * x) := by
      calc z * (x * a) = (z * x) * a := by group
        _ = (x * z) * a := by rw [hzx]
        _ = x * (z * a) := by group
        _ = (z * a) * x := h
        _ = z * (a * x) := by group
    exact mul_left_cancel h1
  · intro h
    calc x * (z * a) = (x * z) * a := by group
      _ = (z * x) * a := by rw [hzx]
      _ = z * (x * a) := by group
      _ = z * (a * x) := by rw [h]
      _ = (z * a) * x := by group

end

section

open scoped commutatorElement
variable {X : Type} [Group X] {K : Subgroup X}

theorem normalizerMonoidHom_eq_conj (k : ↥K) :
    K.normalizerMonoidHom ⟨(k : X), Subgroup.le_normalizer k.2⟩ = MulAut.conj k := by
  ext y
  rfl

end

section

open scoped commutatorElement
variable {X : Type} {Y : Type} [Group X] [Group Y] (e : X ≃* Y) {t : X}

theorem map_mem_centralizer {x : X} (hx : x ∈ Subgroup.centralizer ({t} : Set X)) :
    e x ∈ Subgroup.centralizer ({e t} : Set Y) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  exact hx.map e

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

theorem comm_inv_inv_of_central {a b : Y} (h : ⁅a, b⁆ ∈ Subgroup.center Y) :
    ⁅a⁻¹, b⁻¹⁆ = ⁅a, b⁆ := by
  have hk := Subgroup.mem_center_iff.mp h (a⁻¹ * b⁻¹)
  calc ⁅a⁻¹, b⁻¹⁆ = a⁻¹ * b⁻¹ * ⁅a, b⁆ * (b * a) := by simp only [commutatorElement_def]; group
    _ = ⁅a, b⁆ * (a⁻¹ * b⁻¹) * (b * a) := by rw [hk]
    _ = ⁅a, b⁆ := by group

theorem commutatorElement_conj (g u v : Y) : ⁅g * u * g⁻¹, g * v * g⁻¹⁆ = g * ⁅u, v⁆ * g⁻¹ := by
  rw [commutatorElement_def, commutatorElement_def]; group

theorem commutatorElement_pow_left_of_mem_center {x y : Y} (hc : ⁅x, y⁆ ∈ Subgroup.center Y)
    (n : ℕ) : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcn : ⁅x, y⁆ ^ n ∈ Subgroup.center Y := Subgroup.pow_mem _ hc n
    calc ⁅x ^ (n + 1), y⁆ = x * ⁅x ^ n, y⁆ * (y * x⁻¹ * y⁻¹) := by
          simp only [commutatorElement_def, pow_succ']
          group
      _ = ⁅x, y⁆ ^ n * (x * y * x⁻¹ * y⁻¹) := by
          rw [ih, Subgroup.mem_center_iff.1 hcn x]
          simp only [mul_assoc]
      _ = ⁅x, y⁆ ^ (n + 1) := by rw [pow_succ, commutatorElement_def]

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem commutatorElement_inv_left_of_comm {x z : Γ} (h : x * ⁅x, z⁆ = ⁅x, z⁆ * x) :
    ⁅x⁻¹, z⁆ = ⁅x, z⁆⁻¹ := by
  have e : ⁅x⁻¹, z⁆ = x⁻¹ * ⁅x, z⁆⁻¹ * x := by
    simp only [commutatorElement_def]
    group
  have h' : x⁻¹ * ⁅x, z⁆⁻¹ = ⁅x, z⁆⁻¹ * x⁻¹ := by
    calc x⁻¹ * ⁅x, z⁆⁻¹ = (⁅x, z⁆ * x)⁻¹ := by group
      _ = (x * ⁅x, z⁆)⁻¹ := by rw [h]
      _ = ⁅x, z⁆⁻¹ * x⁻¹ := by group
  rw [e, h', inv_mul_cancel_right]

theorem map_conj_le_centralizer {H X : Subgroup Γ} (hX : X ≤ Subgroup.centralizer (H : Set Γ))
    (g : Γ) : X.map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ((H.map (MulAut.conj g).toMonoidHom : Subgroup Γ) : Set Γ) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, hk, rfl⟩
  rw [← map_mul, Subgroup.mem_centralizer_iff.mp (hX hx) k hk, map_mul]

end

section

open scoped commutatorElement
variable {Γ : Type} [Group Γ]

theorem mem_centralizer_zpowers_of_comm {a x : Γ} (h : a * x = x * a) :
    a ∈ Subgroup.centralizer ((Subgroup.zpowers x : Subgroup Γ) : Set Γ) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  exact (Commute.zpow_left (show Commute x a from h.symm) k).eq

end

section

open scoped commutatorElement IsMulCommutative
open Subgroup
variable {P : Type*} [Group P]

theorem ecp_comm_center_right (a : P) {t : P} (ht : t ∈ center P) : ⁅a, t⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp ht a)

end

section

open scoped commutatorElement IsMulCommutative
variable {E : Type*} [Group E]

theorem commutatorElement_mul_right_of_mem_center {u v w : E}
    (h : ⁅u, w⁆ ∈ Subgroup.center E) : ⁅u, v * w⁆ = ⁅u, v⁆ * ⁅u, w⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅u, v⁆,
    Subgroup.mem_center_iff.mp h v, mul_assoc, mul_inv_cancel_right]

end

section

open scoped commutatorElement Matrix
variable {G : Type} [Group G]

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_calc {a w t c : G} (haw : a * w = w * a) (hc : ⁅a, t⁆ = c) (hcw : c * w = w * c)
    (hct : c * t = t * c) : ⁅⁅a, w * t⁆, w * t⁆ = 1 := by
  have e1 : ⁅a, w * t⁆ = c := by
    rw [← hc, commutatorElement_def, commutatorElement_def]
    calc a * (w * t) * a⁻¹ * (w * t)⁻¹ = (a * w) * t * a⁻¹ * t⁻¹ * w⁻¹ := by group
      _ = w * (a * t * a⁻¹ * t⁻¹) * w⁻¹ := by rw [haw]; group
      _ = a * t * a⁻¹ * t⁻¹ := by
          have : (a * t * a⁻¹ * t⁻¹) * w = w * (a * t * a⁻¹ * t⁻¹) := by
            rw [← commutatorElement_def, hc]; exact hcw
          rw [← this]; group
  rw [e1, commutatorElement_def]
  have hct' : t * c⁻¹ = c⁻¹ * t := by
    calc t * c⁻¹ = c⁻¹ * (c * t) * c⁻¹ := by group
      _ = c⁻¹ * (t * c) * c⁻¹ := by rw [hct]
      _ = c⁻¹ * t := by group
  calc c * (w * t) * c⁻¹ * (w * t)⁻¹ = c * w * (t * c⁻¹) * t⁻¹ * w⁻¹ := by group
    _ = c * w * c⁻¹ * w⁻¹ := by rw [hct']; group
    _ = 1 := by rw [hcw]; group

end

section

variable {A : Type*} {B : Type*} [Group A] [Group B]

theorem le_centralizer_map_iff (φ : A →* B) (hφ : Function.Injective φ)
    (H₁ H₂ : Subgroup A) :
    H₁.map φ ≤ Subgroup.centralizer (H₂.map φ : Set B) ↔
      H₁ ≤ Subgroup.centralizer (H₂ : Set A) := by
  constructor
  · intro h x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => hφ ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp (h ⟨x, hx, rfl⟩) (φ y) ⟨y, hy, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp (h hx) y hy]

end

section

variable {A : Type*} {B : Type*} [Group A] [Group B] (f : A →* B)

theorem map_mem_centralizer_iff (hf : Function.Injective f) (V : Subgroup A) (c : A) :
    f c ∈ Subgroup.centralizer ((V.map f : Subgroup B) : Set B) ↔
      c ∈ Subgroup.centralizer (V : Set A) := by
  simp only [Subgroup.mem_centralizer_iff]
  constructor
  · intro H v hv
    exact hf (by simpa using H (f v) ⟨v, hv, rfl⟩)
  · rintro H _ ⟨v, hv, rfl⟩
    simpa using congrArg f (H v hv)

end

section

variable {C : Type} {G : Type} [Group C] [Group G] {ψ : C →* G}

theorem map_cen_eq (hψ : Function.Injective ψ) (c : C) :
    (Subgroup.centralizer {c}).map ψ = ψ.range ⊓ Subgroup.centralizer {ψ c} := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    exact (Subgroup.mem_centralizer_singleton_iff.mp hu).map ψ
  · rintro ⟨⟨u, rfl⟩, hy⟩
    refine ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr ?_, rfl⟩
    exact Commute.of_map hψ (Subgroup.mem_centralizer_singleton_iff.mp hy)

end

section

variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
theorem le_centralizer_of_sq {A : Subgroup D} (hA : ∀ x ∈ A, x ^ 2 = 1) :
    A ≤ Subgroup.centralizer (A : Set D) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have h1 : (y * x) * (y * x) = 1 := by rw [← pow_two]; exact hA _ (A.mul_mem hy hx)
  have h2 : x * x = 1 := by rw [← pow_two]; exact hA _ hx
  have h3 : y * y = 1 := by rw [← pow_two]; exact hA _ hy
  have hxi : x⁻¹ = x := (eq_inv_of_mul_eq_one_left h2).symm
  have hyi : y⁻¹ = y := (eq_inv_of_mul_eq_one_left h3).symm
  have hyxi : (y * x)⁻¹ = y * x := (eq_inv_of_mul_eq_one_left h1).symm
  calc y * x = (y * x)⁻¹ := hyxi.symm
    _ = x⁻¹ * y⁻¹ := mul_inv_rev y x
    _ = x * y := by rw [hxi, hyi]

end

section

variable {G : Type u} [Group G]

end

section

variable {G : Type*} [Group G]

theorem cKind_mem_normalizer {b : G} {L : Subgroup G}
    (h : L ≤ Subgroup.centralizer ({b} : Set G)) : b ∈ Subgroup.normalizer (L : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hcb : ∀ y ∈ L, b * y * b⁻¹ = y := fun y hy => by
    have : y * b = b * y := Subgroup.mem_centralizer_singleton_iff.1 (h hy)
    rw [← this]; group
  constructor
  · intro hx; rw [hcb x hx]; exact hx
  · intro hx
    have hc : (b * x * b⁻¹) * b = b * (b * x * b⁻¹) :=
      Subgroup.mem_centralizer_singleton_iff.1 (h hx)
    have h1 : b * x = b * (b * x * b⁻¹) := by
      rw [inv_mul_cancel_right] at hc; exact hc
    have h2 : x = b * x * b⁻¹ := mul_left_cancel h1
    rw [h2]; exact hx

theorem fixed_of_mem_zpowers_abs {σ : MulAut G} {x : G} (h : σ x = x) {ε : MulAut G}
    (hε : ε ∈ Subgroup.zpowers σ) : ε x = x := by
  have hσ : σ ∈ MulAction.stabilizer (MulAut G) x := by
    rw [MulAction.mem_stabilizer_iff]
    exact h
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (MulAut G) x := Subgroup.zpowers_le.2 hσ
  have := hle hε
  rwa [MulAction.mem_stabilizer_iff] at this

theorem inf_centralizer_zpowers (K : Subgroup G) (x : G) :
    K ⊓ Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G) =
      K ⊓ Subgroup.centralizer ({x} : Set G) := by
  ext y
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe,
    Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, h x (Subgroup.mem_zpowers x)⟩
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ((Commute.zpow_left h k).eq)

theorem le_centralizer_of_inv {u : G} {K : Subgroup G}
    (hinv : ∀ x ∈ K, u * x * u⁻¹ = x⁻¹) : K ≤ Subgroup.centralizer (K : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have h1 := hinv _ (K.mul_mem hx hy)
  rw [show u * (x * y) * u⁻¹ = (u * x * u⁻¹) * (u * y * u⁻¹) by group, hinv x hx,
    hinv y hy, mul_inv_rev] at h1
  have := congrArg (·⁻¹) h1
  simp only [mul_inv_rev, inv_inv] at this
  exact this

theorem map_subtype_centralizer_subgroupOf {K X : Subgroup G} (hXK : X ≤ K) :
    (Subgroup.centralizer ((X.subgroupOf K : Subgroup K) : Set K)).map K.subtype =
      K ⊓ Subgroup.centralizer (X : Set G) := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    have := Subgroup.mem_centralizer_iff.mp hk ⟨y, hXK hy⟩ hy
    exact congrArg Subtype.val this
  · rintro ⟨hgK, hg⟩
    refine ⟨⟨g, hgK⟩, Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
    intro y hy
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hg y hy)

theorem subgroupOf_centralizer {X E : Subgroup G} (hEX : E ≤ X) :
    (X ⊓ Subgroup.centralizer (E : Set G)).subgroupOf X =
      Subgroup.centralizer ((E.subgroupOf X : Subgroup ↥X) : Set ↥X) := by
  ext z
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
    SetLike.mem_coe, SetLike.coe_mem, true_and]
  constructor
  · intro h y hy
    exact Subtype.ext (h y hy)
  · intro h y hy
    exact congrArg Subtype.val (h ⟨y, hEX hy⟩ hy)

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem om_centralizer_map_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (F : Subgroup G) :
    (Subgroup.centralizer (F : Set G)).map (e : G →* H) =
      Subgroup.centralizer ((F.map (e : G →* H) : Subgroup H) : Set H) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hx
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨z, hz, rfl⟩
    have := hx z hz
    simp only [← map_mul, this]
  · intro hy
    rw [Subgroup.mem_centralizer_iff] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro z hz
    have h1 := hy (e z) ⟨z, hz, rfl⟩
    apply e.injective
    simp only [map_mul]
    simpa using h1

end

section

variable {G : Type*} [Group G] {A : Subgroup G}

theorem mem_centralizer_of_forall {n : G} (h : ∀ x ∈ A, n * x * n⁻¹ = x) :
    n ∈ Subgroup.centralizer (A : Set G) :=
  Subgroup.mem_centralizer_iff.mpr fun x hx => by
    calc x * n = n * x * n⁻¹ * n := by rw [h x hx]
      _ = n * x := by group

end

section

variable {G : Type*} [Group G] {G' : Subgroup G}

theorem centralizer_subtype_eq (t : G') :
    Subgroup.centralizer ({t} : Set G') =
      (Subgroup.centralizer ({(t : G)} : Set G)).subgroupOf G' := by
  ext c
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, Submonoid.commute_coe_coe]

end

section

variable {G : Type*} [Group G] {s : ℕ} {G' : Type*} [Group G']

theorem centralizer_image_mulEquiv (e : G ≃* G') (S : Set G) :
    Subgroup.centralizer (e '' S) = (Subgroup.centralizer S).map e.toMonoidHom := by
  ext y
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff]
  constructor
  · intro h s hs
    have h2 := congrArg e.symm (h (e s) ⟨s, hs, rfl⟩)
    simpa [map_mul] using h2
  · rintro h _ ⟨s, hs, rfl⟩
    have h2 := congrArg e (h s hs)
    simpa [map_mul] using h2

end

section

variable {G : Type*} {G' : Type*} [Group G] [Group G']

theorem map_inf_centralizer_singleton (f : G →* G') (hf : Function.Injective f)
    (A : Subgroup G) (x : G) :
    (A ⊓ Subgroup.centralizer ({x} : Set G)).map f =
      A.map f ⊓ Subgroup.centralizer ({f x} : Set G') := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hax.map f⟩
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, Commute.of_map hf h⟩, rfl⟩

end

section

variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem centralizer_bot_eq_top :
    Subgroup.centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
  rw [Subgroup.coe_bot, Subgroup.centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
  exact Subgroup.one_mem _

theorem conj_mem_centralizer_of_normalizer {S : Set G} {g k : G}
    (hg : g ∈ Subgroup.normalizer S) (hk : k ∈ Subgroup.centralizer S) :
    g * k * g⁻¹ ∈ Subgroup.centralizer S := by
  rw [Subgroup.mem_centralizer_iff] at hk ⊢
  intro h hh
  have h1 : g⁻¹ * h * g ∈ S := (Subgroup.mem_set_normalizer_iff''.1 hg h).1 hh
  have h2 := hk _ h1
  calc h * (g * k * g⁻¹) = g * ((g⁻¹ * h * g) * k) * g⁻¹ := by group
    _ = g * (k * (g⁻¹ * h * g)) * g⁻¹ := by rw [h2]
    _ = g * k * g⁻¹ * h := by group

theorem le_centralizer_of_le_abelian {A B W : Subgroup G} (hW : IsMulCommutative ↥W)
    (hA : A ≤ W) (hB : B ≤ W) : A ≤ Subgroup.centralizer (B : Set G) := fun a ha => by
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  exact congrArg Subtype.val (hW.is_comm.comm (⟨b, hB hb⟩ : ↥W) ⟨a, hA ha⟩)

theorem le_centralizer_of_mul_left {N : Subgroup G} {a b : G}
    (h₁ : N ≤ Subgroup.centralizer ({a} : Set G))
    (h₂ : N ≤ Subgroup.centralizer ({a * b} : Set G)) :
    N ≤ Subgroup.centralizer ({b} : Set G) := by
  intro n hn
  have c₁ : Commute n a := Subgroup.mem_centralizer_singleton_iff.mp (h₁ hn)
  have c₂ : Commute n (a * b) := Subgroup.mem_centralizer_singleton_iff.mp (h₂ hn)
  have := c₁.inv_right.mul_right c₂
  rw [inv_mul_cancel_left] at this
  exact Subgroup.mem_centralizer_singleton_iff.mpr this

theorem le_centralizer_of_mul_right {N : Subgroup G} {a b : G}
    (h₁ : N ≤ Subgroup.centralizer ({b} : Set G))
    (h₂ : N ≤ Subgroup.centralizer ({a * b} : Set G)) :
    N ≤ Subgroup.centralizer ({a} : Set G) := by
  intro n hn
  have c₁ : Commute n b := Subgroup.mem_centralizer_singleton_iff.mp (h₁ hn)
  have c₂ : Commute n (a * b) := Subgroup.mem_centralizer_singleton_iff.mp (h₂ hn)
  have := c₂.mul_right c₁.inv_right
  rw [mul_inv_cancel_right] at this
  exact Subgroup.mem_centralizer_singleton_iff.mpr this

theorem le_centralizer_symm {A B : Subgroup G} (h : A ≤ Subgroup.centralizer (B : Set G)) :
    B ≤ Subgroup.centralizer (A : Set G) := fun b hb =>
  Subgroup.mem_centralizer_iff.mpr fun _ ha => (Subgroup.mem_centralizer_iff.mp (h ha) b hb).symm

theorem mem_centralizer_zpowers {h d : G} (hd : d * h = h * d) :
    d ∈ Subgroup.centralizer ((Subgroup.zpowers h : Subgroup G) : Set G) := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  exact Subgroup.mem_centralizer_singleton_iff.mpr hd

theorem mem_centralizer_zpowers_of {x y : G} (hx : x ∈ Subgroup.centralizer {y}) :
    x ∈ Subgroup.centralizer (Subgroup.zpowers y : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  have hc : Commute x y := Subgroup.mem_centralizer_singleton_iff.mp hx
  exact ((hc.zpow_right k).eq).symm

theorem normalizer_inf_centralizer {M N : Subgroup G}
    (hNM : M ≤ Subgroup.normalizer (N : Set G)) :
    M ≤ Subgroup.normalizer ((M ⊓ Subgroup.centralizer (N : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro m hm c hc
  obtain ⟨hcM, hcN⟩ := Subgroup.mem_inf.mp hc
  refine Subgroup.mem_inf.mpr ⟨M.mul_mem (M.mul_mem hm hcM) (M.inv_mem hm), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have hn' : m⁻¹ * n * m ∈ N := by
    have h1 := (Subgroup.mem_normalizer_iff.mp (hNM (M.inv_mem hm)) n).mp hn
    rwa [inv_inv] at h1
  have h1 := Subgroup.mem_centralizer_iff.mp hcN _ hn'
  calc n * (m * c * m⁻¹) = m * ((m⁻¹ * n * m) * c) * m⁻¹ := by group
    _ = m * (c * (m⁻¹ * n * m)) * m⁻¹ := by rw [h1]
    _ = m * c * m⁻¹ * n := by group

theorem normalizer_le_normalizer_CE (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (X : Set G) : Set G) :=
  Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.centralizer_le_normalizer _)

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_b_le_normalizer {b : G} {L : Subgroup G}
    (hLb : L ≤ Subgroup.centralizer {b})
    (hN : (L.subgroupOf (Subgroup.centralizer {b})).Normal) :
    Subgroup.centralizer ({b} : Set G) ≤ Subgroup.normalizer (L : Set G) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hLb).mp hN

omit [Finite G] in
theorem centralizer_le_of_conj {H : Subgroup G} {u v : G} (hv : v ∈ H)
    (h : Subgroup.centralizer ({v⁻¹ * u * v} : Set G) ≤ H) :
    Subgroup.centralizer ({u} : Set G) ≤ H := by
  intro c hc
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  have hc' : v⁻¹ * c * v ∈ Subgroup.centralizer ({v⁻¹ * u * v} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc v⁻¹ * c * v * (v⁻¹ * u * v) = v⁻¹ * (c * u) * v := by group
      _ = v⁻¹ * (u * c) * v := by rw [hc]
      _ = v⁻¹ * u * v * (v⁻¹ * c * v) := by group
  have := H.mul_mem (H.mul_mem hv (h hc')) (H.inv_mem hv)
  simpa [mul_assoc] using this

omit [Finite G] in
theorem commuting_symm {A B : Subgroup G}
    (h : A ≤ Subgroup.centralizer (B : Set G) ∧ A ⊓ B = ⊥) :
    B ≤ Subgroup.centralizer (A : Set G) ∧ B ⊓ A = ⊥ := by
  refine ⟨fun x hx => ?_, by rw [inf_comm]; exact h.2⟩
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact ((Subgroup.mem_centralizer_iff.1 (h.1 hy)) x hx).symm

omit [Finite G] in
theorem conj_eq_of_mem_centralizer_of_mem_zpowers {b y z : G} (hy : y ∈ Subgroup.centralizer ({b} : Set G))
    (hz : z ∈ Subgroup.zpowers b) : y * z * y⁻¹ = z := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hc : Commute y b := (Subgroup.mem_centralizer_iff.1 hy b rfl).symm
  rw [mul_inv_eq_iff_eq_mul]
  exact (hc.zpow_right n).eq

omit [Finite G] in
theorem conj_mem_centralizer_of_le {M X₀ : Subgroup G} (hn : M ≤ Subgroup.normalizer (X₀ : Set G))
    {m k : G} (hm : m ∈ M) (hk : k ∈ Subgroup.centralizer (X₀ : Set G)) :
    m * k * m⁻¹ ∈ Subgroup.centralizer (X₀ : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hx' : m⁻¹ * x * m ∈ X₀ := by
    have := (Subgroup.mem_normalizer_iff.1 (hn (M.inv_mem hm)) x).1 hx
    simpa using this
  have h1 := Subgroup.mem_centralizer_iff.1 hk _ hx'
  calc x * (m * k * m⁻¹) = m * ((m⁻¹ * x * m) * k) * m⁻¹ := by group
    _ = m * (k * (m⁻¹ * x * m)) * m⁻¹ := by rw [h1]
    _ = m * k * m⁻¹ * x := by group

omit [Finite G] in
theorem ggCentralizer_closure_pair (d y : G) :
    Subgroup.centralizer (Subgroup.closure ({d, y} : Set G) : Set G) =
      Subgroup.centralizer {d} ⊓ Subgroup.centralizer {y} := by
  rw [Subgroup.centralizer_closure]
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Subgroup.mem_inf]

omit [Finite G] in
theorem input31_le_centralizer_of_le {X Y Z : Subgroup G}
    (h : X ≤ Subgroup.centralizer (Y : Set G)) (hZ : Z ≤ Y) :
    X ≤ Subgroup.centralizer (Z : Set G) :=
  fun _x hx => Subgroup.mem_centralizer_iff.2 fun z hz =>
    Subgroup.mem_centralizer_iff.1 (h hx) z (hZ hz)

omit [Finite G] in
theorem l2c_conj_mem_cent {x g c : G} (hg : g ∈ Subgroup.centralizer ({x} : Set G))
    (hc : c ∈ Subgroup.centralizer ({x} : Set G)) :
    g * c * g⁻¹ ∈ Subgroup.centralizer ({x} : Set G) := by
  have hgx : g * x = x * g := Subgroup.mem_centralizer_singleton_iff.1 hg
  have hgi : g⁻¹ * x = x * g⁻¹ := Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.inv_mem _ hg)
  have hcx : c * x = x * c := Subgroup.mem_centralizer_singleton_iff.1 hc
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc g * c * g⁻¹ * x = g * c * (g⁻¹ * x) := by group
    _ = g * c * (x * g⁻¹) := by rw [hgi]
    _ = g * (c * x) * g⁻¹ := by group
    _ = g * (x * c) * g⁻¹ := by rw [hcx]
    _ = (g * x) * c * g⁻¹ := by group
    _ = (x * g) * c * g⁻¹ := by rw [hgx]
    _ = x * (g * c * g⁻¹) := by group

omit [Finite G] in
theorem le_centralizer_closure_pair {N : Subgroup G} {x y : G}
    (hx : N ≤ Subgroup.centralizer ({x} : Set G)) (hy : N ≤ Subgroup.centralizer ({y} : Set G)) :
    N ≤ Subgroup.centralizer ((Subgroup.closure ({x, y} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.centralizer_closure]
  intro n hn
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rcases hh with rfl | rfl
  · exact (Subgroup.mem_centralizer_singleton_iff.mp (hx hn)).symm
  · exact (Subgroup.mem_centralizer_singleton_iff.mp (hy hn)).symm

omit [Finite G] in
theorem le_centralizer_of_mem_inf {A U : Subgroup G} {x : G}
    (hx : x ∈ A ⊓ Subgroup.centralizer (U : Set G)) :
    U ≤ Subgroup.centralizer ({x} : Set G) := fun u hu =>
  Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hx.2 u hu)

omit [Finite G] in
theorem mem_normalizer_centralizer_of_mem_normalizer_zpowers {d w : G}
    (hw : w ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G)) :
    w ∈ Subgroup.normalizer (Subgroup.centralizer ({d} : Set G) : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G), ∀ x : G,
      x ∈ Subgroup.centralizer ({d} : Set G) →
        g * x * g⁻¹ ∈ Subgroup.centralizer ({d} : Set G) := by
    intro g hg x hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    have hd' : g⁻¹ * d * g ∈ Subgroup.zpowers d := by
      have := (Subgroup.mem_normalizer_iff.mp (inv_mem hg) d).mp (Subgroup.mem_zpowers d)
      simpa using this
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hd'
    have hxk : x * d ^ k = d ^ k * x := (Commute.zpow_right hx k).eq
    calc g * x * g⁻¹ * d = g * (x * (g⁻¹ * d * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * d * g) * x) * g⁻¹ := by rw [← hk, hxk]
      _ = d * (g * x * g⁻¹) := by group
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key w hw x, fun hx => ?_⟩
  have := key w⁻¹ (inv_mem hw) _ hx
  simpa [mul_assoc] using this

omit [Finite G] in
theorem normalizerMonoidHom_val {L : Subgroup G} (γ : ↥(Subgroup.normalizer (L : Set G))) (x : ↥L) :
    ((L.normalizerMonoidHom γ x : ↥L) : G) = (γ : G) * x * (γ : G)⁻¹ := rfl

end

section

variable {G : Type} [Group G] [Finite G] {E : Subgroup G}

omit [Finite G] in
theorem le_normalizer_inf_centralizer' {H : Subgroup G} (hHN : H ≤ Subgroup.normalizer (E : Set G)) :
    H ≤ Subgroup.normalizer ((H ⊓ Subgroup.centralizer (E : Set G) : Subgroup G) : Set G) := by
  have key : ∀ g ∈ H, ∀ x ∈ Subgroup.centralizer (E : Set G), g * x * g⁻¹ ∈
      Subgroup.centralizer (E : Set G) := by
    intro g hg x hx
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    have hgN := hHN hg
    have h1 : g⁻¹ * e * g ∈ E := by
      have := (Subgroup.mem_normalizer_iff.mp (hHN (H.inv_mem hg)) e).mp he
      simpa using this
    have h2 := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * e * g) h1
    calc e * (g * x * g⁻¹) = g * ((g⁻¹ * e * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * e * g)) * g⁻¹ := by rw [h2]
      _ = (g * x * g⁻¹) * e := by group
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨hxH, hxC⟩
    exact ⟨H.mul_mem (H.mul_mem hg hxH) (H.inv_mem hg), key g hg x hxC⟩
  · rintro ⟨hxH, hxC⟩
    have h1 : x = g⁻¹ * (g * x * g⁻¹) * g := by group
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact H.mul_mem (H.mul_mem (H.inv_mem hg) hxH) hg
    · rw [h1]
      have := key g⁻¹ (H.inv_mem hg) _ hxC
      simpa using this

omit [Finite G] in
theorem notation_centralizer_le_normalizer : Subgroup.centralizer (E : Set G) ≤
    Subgroup.normalizer (E : Set G) := by
  intro c hc
  rw [Subgroup.mem_normalizer_iff]
  intro e
  rw [Subgroup.mem_centralizer_iff] at hc
  constructor
  · intro he
    rw [← hc e he, mul_inv_cancel_right]
    exact he
  · intro he
    have h := hc
    by_contra hne
    apply hne
    have hce : c * e * c⁻¹ ∈ E := he
    have hc' : ∀ x ∈ E, c⁻¹ * x = x * c⁻¹ := by
      intro x hx
      have := h x hx
      calc c⁻¹ * x = c⁻¹ * x * c * c⁻¹ := by group
        _ = c⁻¹ * (c * x) * c⁻¹ := by rw [mul_assoc c⁻¹ x c, ← this]
        _ = x * c⁻¹ := by group
    have := hc' _ hce
    have e1 : e = c⁻¹ * (c * e * c⁻¹) * c := by group
    rw [e1, this]
    convert hce using 1
    group

end

section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {j : G}

omit [Finite G] in
theorem mem_normalizer_inf_centralizer_singleton_of_mem {g : G} (hgK : g ∈ Subgroup.normalizer (K : Set G))
    (hgj : g ∈ Subgroup.centralizer ({j} : Set G)) :
    g ∈ Subgroup.normalizer ((K ⊓ Subgroup.centralizer ({j} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hgc : g ∈ Subgroup.normalizer ((Subgroup.centralizer ({j} : Set G) : Subgroup G) :
      Set G) := Subgroup.le_normalizer hgj
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Subgroup.mem_normalizer_iff.mp hgK h).mp h1,
      (Subgroup.mem_normalizer_iff.mp hgc h).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Subgroup.mem_normalizer_iff.mp hgK h).mpr h1,
      (Subgroup.mem_normalizer_iff.mp hgc h).mpr h2⟩

end

section

variable {G : Type} [Group G] {z : G} {j : G}

end

section

variable {G : Type} {G' : Type} [Group G] [Group G'] {f : G →* G'}

theorem mem_centralizer_map_iff_of_injective (hf : Function.Injective f) {P : Subgroup G} {g : G} :
    f g ∈ Subgroup.centralizer (P.map f : Set G') ↔ g ∈ Subgroup.centralizer (P : Set G) := by
  simp only [Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    exact hf (by rw [map_mul, map_mul]; exact h (f x) ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [← map_mul, ← map_mul, h x hx]

end

section

variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem conj_mem_inf_centralizer_self {T : Subgroup K} {e : K}
    (he : e ∈ Subgroup.normalizer (T : Set K)) {z : K}
    (hz : z ∈ T ⊓ Subgroup.centralizer (T : Set K)) :
    e * z * e⁻¹ ∈ T ⊓ Subgroup.centralizer (T : Set K) := by
  refine ⟨(Subgroup.mem_normalizer_iff.1 he z).1 hz.1, Subgroup.mem_centralizer_iff.2 ?_⟩
  intro y hy
  have hy' : e⁻¹ * y * e ∈ T := by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ he) y).1 hy
    simpa using this
  have hc := Subgroup.mem_centralizer_iff.1 hz.2 _ hy'
  calc y * (e * z * e⁻¹) = e * ((e⁻¹ * y * e) * z) * e⁻¹ := by group
    _ = e * (z * (e⁻¹ * y * e)) * e⁻¹ := by rw [hc]
    _ = e * z * e⁻¹ * y := by group

end

section

variable {L : Type*} {G : Type*} [Group L] [Group G]

theorem mem_centralizer_image_iff (e : L ≃* G) (S : Set L) (x : L) :
    e x ∈ Subgroup.centralizer (e '' S) ↔ x ∈ Subgroup.centralizer S := by
  simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_image, ← map_mul, e.injective.eq_iff]

end

section

variable {L : Type} [Group L] [Finite L]

omit [Finite L] in
theorem commutator_mem_centralizer {y w₁ w₂ : L}
    (h₁ : w₁ ∈ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup L) : Set L))
    (h₂ : w₂ ∈ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup L) : Set L)) :
    w₁ * w₂ * w₁⁻¹ * w₂⁻¹ ∈ Subgroup.centralizer ({y} : Set L) := by
  have key : ∀ u v : L, u ∈ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup L) : Set L) →
      v ∈ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup L) : Set L) →
      u * v * y * (u * v)⁻¹ = v * u * y * (v * u)⁻¹ := by
    intro u v hu hv
    obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hu y).mp (Subgroup.mem_zpowers y))
    obtain ⟨kv, hkv⟩ := Subgroup.mem_zpowers_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hv y).mp (Subgroup.mem_zpowers y))
    have hcu : ∀ k : ℤ, u * y ^ k * u⁻¹ = y ^ (ku * k) := by
      intro k
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, ← hku, ← zpow_mul]
    have hcv : ∀ k : ℤ, v * y ^ k * v⁻¹ = y ^ (kv * k) := by
      intro k
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, ← hkv, ← zpow_mul]
    have e1 : u * v * y * (u * v)⁻¹ = u * (v * y ^ (1 : ℤ) * v⁻¹) * u⁻¹ := by
      rw [zpow_one]; group
    have e2 : v * u * y * (v * u)⁻¹ = v * (u * y ^ (1 : ℤ) * u⁻¹) * v⁻¹ := by
      rw [zpow_one]; group
    rw [e1, e2, hcv, hcu, hcu, hcv]
    congr 1
    ring
  have h := key w₁⁻¹ w₂⁻¹ (Subgroup.inv_mem _ h₁) (Subgroup.inv_mem _ h₂)
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc w₁ * w₂ * w₁⁻¹ * w₂⁻¹ * y
      = w₁ * w₂ * (w₁⁻¹ * w₂⁻¹ * y * (w₁⁻¹ * w₂⁻¹)⁻¹) * w₁⁻¹ * w₂⁻¹ := by group
    _ = w₁ * w₂ * (w₂⁻¹ * w₁⁻¹ * y * (w₂⁻¹ * w₁⁻¹)⁻¹) * w₁⁻¹ * w₂⁻¹ := by rw [h]
    _ = y * (w₁ * w₂ * w₁⁻¹ * w₂⁻¹) := by group

end

section

variable {M : Type} [Group M] [Finite M]

omit [Finite M] in
theorem zpowers_normal_of_mem_center {u : M} (huZ : u ∈ Subgroup.center M) :
    (Subgroup.zpowers u).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr huZ)

end

section

variable {P : Type} {G : Type} [Group P] [Group G]

theorem map_inf_centralizer_map {θ : P →* G} (hθ : Function.Injective θ)
    (B J : Subgroup P) :
    B.map θ ⊓ Subgroup.centralizer (J.map θ : Set G) =
      (B ⊓ Subgroup.centralizer (J : Set P)).map θ := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hc⟩
    refine ⟨y, ⟨hy, fun j hj => ?_⟩, rfl⟩
    have := hc (θ j) ⟨j, hj, rfl⟩
    exact hθ (by simpa using this)
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    have := hc j hj
    simpa using congrArg θ this

end

section

variable {R : Type} {R' : Type} [Group R] [Group R']

theorem mem_centralizer_singleton_map_iff (φ : R ≃* R') {a : R} {c : R'} :
    c ∈ Subgroup.centralizer ({φ a} : Set R') ↔
      φ.symm c ∈ Subgroup.centralizer ({a} : Set R) := by
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact (commute_iff_eq _ _).2 (by simpa using congrArg φ.symm h)
  · intro h
    exact (commute_iff_eq _ _).2 (by simpa using congrArg φ h)

end

section

variable {S : Type} [Group S]

end

section

variable {W : Type} [CommGroup W]

theorem zpowers_eq_of_sq {s : MulAut W} (hs : s ^ 2 = 1) {x : MulAut W}
    (hx : x ∈ Subgroup.zpowers s) : x = 1 ∨ x = s := by
  obtain ⟨k, rfl⟩ := hx
  have h2 : s ^ (2 : ℤ) = 1 := by exact_mod_cast hs
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · left
    show s ^ (2 * j) = 1
    rw [zpow_mul, h2, one_zpow]
  · right
    show s ^ (2 * j + 1) = s
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

end

section

variable {W : Type} [Group W]

theorem centralizer_mul_central {a ν : W} (hν : ν ∈ Subgroup.center W) :
    Subgroup.centralizer ({a * ν} : Set W) = Subgroup.centralizer ({a} : Set W) := by
  ext y
  simp only [Subgroup.mem_centralizer_singleton_iff]
  have hνy : y * ν = ν * y := Subgroup.mem_center_iff.mp hν y
  constructor
  · intro h
    calc y * a = y * (a * ν) * ν⁻¹ := by group
      _ = a * ν * y * ν⁻¹ := by rw [h]
      _ = a * (ν * y) * ν⁻¹ := by group
      _ = a * (y * ν) * ν⁻¹ := by rw [hνy]
      _ = a * y := by group
  · intro h
    calc y * (a * ν) = y * a * ν := by group
      _ = a * y * ν := by rw [h]
      _ = a * (y * ν) := by group
      _ = a * (ν * y) := by rw [hνy]
      _ = a * ν * y := by group

end

section

variable {X : Type} [Group X] [Finite X] {D : Subgroup X}

omit [Finite X] in
theorem normalizerMonoidHom_pow_apply {g : X} (hN : g ∈ Subgroup.normalizer (D : Set X))
    (k : ℕ) (x : D) :
    (((D.normalizerMonoidHom ⟨g, hN⟩ ^ k) x : D) : X) = g ^ k * x * (g ^ k)⁻¹ := by
  rw [← map_pow]
  rfl

end

section

variable {X : Type} [Group X] [Finite X] {L : Subgroup X}

omit [Finite X] in
theorem mem_center_of_mem_centralizer_twistedA {l : L}
    (hl : (l : X) ∈ Subgroup.centralizer (L : Set X)) : l ∈ Subgroup.center L :=
  Subgroup.mem_center_iff.mpr fun g => Subtype.ext
    (Subgroup.mem_centralizer_iff.mp hl g g.2)

end

section

variable {Y : Type*} [Group Y]

end

section

variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
theorem mem_centralizer_zpowers151b {s k : Y} (h : k * s = s * k) :
    k ∈ Subgroup.centralizer (Subgroup.zpowers s : Set Y) := by
  refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact (Commute.zpow_left (show Commute s k from h.symm) j).eq

end

section

variable {Y : Type} [Group Y]

theorem commutatorElement_mem_centralizer_C8 {L : Subgroup Y} {t w : Y}
    (ht : t ∈ Subgroup.centralizer (L : Set Y)) (hw : w ∈ Subgroup.normalizer (L : Set Y)) :
    t * w * t⁻¹ * w⁻¹ ∈ Subgroup.centralizer (L : Set Y) := by
  have hN : Subgroup.normalizer (L : Set Y) ≤
      Subgroup.normalizer (Subgroup.centralizer (L : Set Y) : Set Y) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.centralizer_le_normalizer _)).mp
      (Subgroup.normal_subgroupOf_centralizer_normalizer _)
  have h1 : w * t⁻¹ * w⁻¹ ∈ Subgroup.centralizer (L : Set Y) :=
    (Subgroup.mem_normalizer_iff.mp (hN hw) t⁻¹).mp (Subgroup.inv_mem _ ht)
  have h2 := Subgroup.mul_mem _ ht h1
  simpa [mul_assoc] using h2

theorem map_conj_eq_of_mem_centralizer {E : Subgroup Y} {x : Y}
    (hx : x ∈ Subgroup.centralizer (E : Set Y)) : E.map (MulAut.conj x).toMonoidHom = E := by
  ext y
  constructor
  · rintro ⟨e, he, rfl⟩
    have h := Subgroup.mem_centralizer_iff.1 hx e he
    show x * e * x⁻¹ ∈ E
    rw [← h, mul_inv_cancel_right]
    exact he
  · intro hy
    refine ⟨y, hy, ?_⟩
    have h := Subgroup.mem_centralizer_iff.1 hx y hy
    show x * y * x⁻¹ = y
    rw [← h, mul_inv_cancel_right]

end

section

variable {Y : Type} [Group Y] [Finite Y] {K₁ : Subgroup Y}

omit [Finite Y] in
theorem normalizerMonoidHom_of_mem {k : Y} (hk : k ∈ K₁) :
    K₁.normalizerMonoidHom ⟨k, Subgroup.le_normalizer hk⟩ = MulAut.conj (⟨k, hk⟩ : K₁) := by
  ext y
  rfl

end

section

variable {Y : Type} [Group Y] {L : Subgroup Y}

theorem mem_center_subtype_iff (t : ↥L) :
    t ∈ Subgroup.center ↥L ↔ (t : Y) ∈ Subgroup.centralizer (L : Set Y) := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h l hl
    exact congrArg Subtype.val (h ⟨l, hl⟩)
  · intro h l
    exact Subtype.ext (h l l.2)

end

section

variable {Y : Type} {Y' : Type} [Group Y] [Group Y']

theorem map_inf_centralizer_subgroup {ι : Y →* Y'} (hι : Function.Injective ι)
    (A B : Subgroup Y) :
    (A ⊓ Subgroup.centralizer (B : Set Y)).map ι =
      A.map ι ⊓ Subgroup.centralizer (B.map ι : Set Y') := by
  ext z
  constructor
  · rintro ⟨w, ⟨hwA, hwC⟩, rfl⟩
    refine ⟨⟨w, hwA, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hwC b hb]
  · rintro ⟨⟨w, hwA, rfl⟩, hwC⟩
    refine ⟨w, ⟨hwA, Subgroup.mem_centralizer_iff.mpr fun b hb => hι ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hwC _ (Subgroup.mem_map_of_mem ι hb)

end

section

variable {Ω : Type} [Group Ω] [Finite Ω] {S : Subgroup Ω}

omit [Finite Ω] in
theorem inf_centralizer_eq_bot_of_center (hZ : Subgroup.center ↥S = ⊥) :
    S ⊓ Subgroup.centralizer (S : Set Ω) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxS, hxC⟩
  have : (⟨x, hxS⟩ : ↥S) ∈ Subgroup.center ↥S := Subgroup.mem_center_iff.2 fun g =>
    Subtype.ext ((Subgroup.mem_centralizer_iff.1 hxC) g g.2)
  rw [hZ, Subgroup.mem_bot] at this
  exact Subgroup.mem_bot.2 (congrArg Subtype.val this)

end

section

universe groupUniverse

open scoped commutatorElement in
theorem a11lg_commutator_mem {G : Type} [Group G] (K : Subgroup G) {a b : G}
    (ha : a ∈ K) (hb : b ∈ K) : ⁅a, b⁆ ∈ K := by
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)

theorem bar_le_centralizer_of_comm {Γ : Type} [Group Γ] {C K : Subgroup Γ}
    (h : ∀ c ∈ C, ∀ x ∈ K, c * x = x * c) : K ≤ Subgroup.centralizer (C : Set Γ) :=
  fun x hx => Subgroup.mem_centralizer_iff.mpr fun c hc => h c hc x hx

theorem burnsideIc_conj_mem_centralizer {G : Type} [Group G] {i c : G} (g : G)
    (hc : c ∈ Subgroup.centralizer ({i} : Set G)) :
    g * c * g⁻¹ ∈ Subgroup.centralizer ({g * i * g⁻¹} : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have := hc i (Set.mem_singleton i)
  calc g * i * g⁻¹ * (g * c * g⁻¹) = g * (i * c) * g⁻¹ := by group
    _ = g * (c * i) * g⁻¹ := by rw [this]
    _ = g * c * g⁻¹ * (g * i * g⁻¹) := by group

theorem cKind_eq_one_of_mem_centralizer {W : Type*} [Group W] {L : Subgroup W}
    (hZ : Subgroup.center ↥L = ⊥) {c : W} (hcL : c ∈ L)
    (hcC : c ∈ Subgroup.centralizer (L : Set W)) : c = 1 := by
  have hzc : (⟨c, hcL⟩ : ↥L) ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    simpa only [Subgroup.coe_mul] using Subgroup.mem_centralizer_iff.mp hcC (g : W) g.2
  rw [hZ, Subgroup.mem_bot] at hzc
  exact congrArg Subtype.val hzc

theorem centralizer_cinv_eq {G : Type} [Group G] {x : G} :
    Subgroup.centralizer ({x⁻¹} : Set G) = Subgroup.centralizer ({x} : Set G) := by
  ext c
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h2 : x * c = c * x := by
      calc x * c = x * (c * x⁻¹) * x := by group
        _ = x * (x⁻¹ * c) * x := by rw [h]
        _ = c * x := by group
    exact h2.symm
  · intro h
    calc c * x⁻¹ = x⁻¹ * (x * c) * x⁻¹ := by group
      _ = x⁻¹ * (c * x) * x⁻¹ := by rw [h]
      _ = x⁻¹ * c := by group

open Subgroup in
theorem centralizer_comap {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (z : A) : (centralizer ({e z} : Set B)).comap e.toMonoidHom = centralizer ({z} : Set A) := by
  ext x
  simp only [mem_comap, MulEquiv.coe_toMonoidHom, mem_centralizer_singleton_iff]
  exact commute_map_iff (f := e.toMonoidHom) e.injective

theorem centralizer_conj_mem_fixed
    {G : Type u} [Group G] (g t x : G)
    (hx : x ∈ Subgroup.centralizer ({g * t * g⁻¹} : Set G)) :
    g⁻¹ * x * g ∈ Subgroup.centralizer ({t} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  have h' : (g⁻¹ * x * g) * t = t * (g⁻¹ * x * g) := by
    calc
      (g⁻¹ * x * g) * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx.eq]
      _ = t * (g⁻¹ * x * g) := by group
  exact h'

lemma centralizer_map_eq_inf_range {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι) (s : H) :
    (Subgroup.centralizer ({s} : Set H)).map ι =
      Subgroup.centralizer ({ι s} : Set G) ⊓ ι.range := by
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hy' : Commute y s := Subgroup.mem_centralizer_singleton_iff.mp hy
    refine ⟨?_, ⟨y, hyx⟩⟩
    change x ∈ Subgroup.centralizer ({ι s} : Set G)
    rw [Subgroup.mem_centralizer_singleton_iff, ← hyx]
    exact hy'.map ι
  · rintro ⟨hx, y, hyx⟩
    rw [Subgroup.mem_map]
    refine ⟨y, ?_, hyx⟩
    change x ∈ Subgroup.centralizer ({ι s} : Set G) at hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    have hx' : Commute (ι y) (ι s) := by rwa [← hyx] at hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Commute.eq (hι (by simpa only [map_mul] using hx'.eq))

theorem centralizer_map_val_eq {G : Type*} [Group G] (C : Subgroup G) (d : G)
    (hd : d ∈ C) :
    (Subgroup.centralizer ({⟨d, hd⟩} : Set C)).map C.subtype =
      Subgroup.centralizer ({d} : Set G) ⊓ C := by
  ext g
  constructor
  · intro hg
    rw [Subgroup.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    rw [Subgroup.mem_inf]
    refine ⟨?_, h.2⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hh ⊢
    exact congrArg Subtype.val hh
  · intro hg
    rw [Subgroup.mem_inf] at hg
    obtain ⟨hg1, hg2⟩ := hg
    rw [Subgroup.mem_centralizer_singleton_iff] at hg1
    refine Subgroup.mem_map.mpr ⟨⟨g, hg2⟩, ?_, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext hg1

theorem centralizer_mulAut_eq {G : Type} [Group G] (β : MulAut G) (x : G) :
    Subgroup.centralizer {β x} = (Subgroup.centralizer {x}).map β.toMonoidHom := by
  ext y
  constructor
  · intro hy
    refine ⟨β.symm y, ?_, by simp⟩
    rw [SetLike.mem_coe]
    rw [Subgroup.mem_centralizer_singleton_iff] at hy ⊢
    have h := congrArg β.symm hy
    rw [map_mul, map_mul, MulEquiv.symm_apply_apply] at h
    exact h
  · rintro ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hs
    rw [Subgroup.mem_centralizer_singleton_iff]
    simpa only [MulEquiv.coe_toMonoidHom] using hs.map β.toMonoidHom

open Subgroup in
theorem centralizer_singleton_subgroupOf {X : Type} [Group X] {J : Subgroup X} {x : X} (hx : x ∈ J) :
    centralizer ({(⟨x, hx⟩ : ↥J)} : Set ↥J) = (centralizer ({x} : Set X)).subgroupOf J := by
  ext y
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

open scoped commutatorElement in
theorem coe_commutator {G : Type*} [Group G] (L : Subgroup G) (u v : ↥L) :
    ((⁅u, v⁆ : ↥L) : G) = ⁅(u : G), (v : G)⁆ := rfl

theorem coe_normalizerMonoidHom_pow {G : Type*} [Group G] (V : Subgroup G)
    (g : Subgroup.normalizer (V : Set G)) (n : ℕ) (v : V) :
    (((V.normalizerMonoidHom g ^ n) v : V) : G) = (g : G) ^ n * v * ((g : G) ^ n)⁻¹ := by
  rw [← map_pow]
  rfl

theorem coe_normalizer_smul {A : Type*} [Group A] {H : Subgroup A}
    (n : ↥(Subgroup.normalizer (H : Set A))) (a : H) :
    ((n • a : H) : A) = (n : A) * (a : A) * (n : A)⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe H n a

open scoped commutatorElement in
theorem comm_mem_left {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] {x : G}
    (hx : x ∈ N) (y : G) : ⁅x, y⁆ ∈ N := by
  rw [commutatorElement_def]
  have h1 := hN.conj_mem _ (inv_mem hx) y
  have h2 := mul_mem hx h1
  simpa [mul_assoc] using h2

open scoped commutatorElement in
theorem commutatorElement_eq_mul_inv_conj {G : Type} [Group G] (g s : G) :
    ⁅g, s⁆ = g * (s * g * s⁻¹)⁻¹ := by
  rw [commutatorElement_def]
  group

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_mem_swap {H : Type*} [Group H] {D : Subgroup H} {x y : H}
    (h : ⁅x, y⁆ ∈ D) : ⁅y, x⁆ ∈ D := by
  rw [show ⁅y, x⁆ = (⁅x, y⁆)⁻¹ from (commutatorElement_inv x y).symm]
  exact D.inv_mem h

open scoped commutatorElement in
theorem commutatorElement_mul_of_central_right {G : Type*} [Group G] (a : G) {b z : G}
    (hz : z ∈ Subgroup.center G) : ⁅a, b * z⁆ = ⁅a, b⁆ := by
  have hza : z * a⁻¹ = a⁻¹ * z := (Subgroup.mem_center_iff.mp hz a⁻¹).symm
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * (z * a⁻¹) * z⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * z) * z⁻¹ * b⁻¹ := by rw [hza]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutator_mem_centralizer_of_normalizes {Q : Type*} [Group Q] {K : Subgroup Q} {u x : Q}
    (hu : u ∈ Subgroup.normalizer (K : Set Q)) (hx : x ∈ Subgroup.centralizer (K : Set Q)) :
    ⁅u, x⁆ ∈ Subgroup.centralizer (K : Set Q) := by
  have h1 : u * x * u⁻¹ ∈ Subgroup.centralizer (K : Set Q) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hk' : u⁻¹ * k * u ∈ K := (Subgroup.mem_normalizer_iff''.mp hu k).mp hk
    have hc := Subgroup.mem_centralizer_iff.mp hx _ hk'
    calc k * (u * x * u⁻¹) = u * ((u⁻¹ * k * u) * x) * u⁻¹ := by group
      _ = u * (x * (u⁻¹ * k * u)) * u⁻¹ := by rw [hc]
      _ = u * x * u⁻¹ * k := by group
  rw [commutatorElement_def]
  exact mul_mem h1 (inv_mem hx)

open scoped commutatorElement in
lemma conj_commutator_mul_self {H : Type*} [Group H] {p v : H} (hv : v * v = 1) :
    v * ⁅p, v⁆ * v⁻¹ * ⁅p, v⁆ = 1 := by
  have hv' : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv
  rw [commutatorElement_def, hv']
  calc v * (p * v * p⁻¹ * v) * v * (p * v * p⁻¹ * v)
      = v * p * v * p⁻¹ * (v * v) * p * v * p⁻¹ * v := by group
    _ = v * p * v * p⁻¹ * p * v * p⁻¹ * v := by rw [hv, mul_one]
    _ = v * p * (v * v) * p⁻¹ * v := by group
    _ = v * p * p⁻¹ * v := by rw [hv, mul_one]
    _ = v * v := by group
    _ = 1 := hv

theorem conj_mem_of_mem_normalizer_inf {G : Type} [Group G] {Bs N : Subgroup G}
    (hsplit : ∀ b ∈ Bs, ∃ g ∈ Bs ⊓ N, g⁻¹ * b ∈ Subgroup.centralizer (N : Set G)) {s : G}
    (hsN : s ∈ N) (hsE : s ∈ Subgroup.normalizer ((Bs ⊓ N : Subgroup G) : Set G)) {b : G}
    (hb : b ∈ Bs) : s * b * s⁻¹ ∈ Bs := by
  obtain ⟨g, hgE, hc⟩ := hsplit b hb
  have hsc : s * (g⁻¹ * b) = (g⁻¹ * b) * s := Subgroup.mem_centralizer_iff.mp hc s hsN
  have hsg : s * g * s⁻¹ ∈ Bs ⊓ N := (Subgroup.mem_normalizer_iff.mp hsE g).mp hgE
  have heq : s * b * s⁻¹ = (s * g * s⁻¹) * (g⁻¹ * b) := by
    calc s * b * s⁻¹ = s * g * s⁻¹ * (s * (g⁻¹ * b) * s⁻¹) := by group
      _ = s * g * s⁻¹ * ((g⁻¹ * b) * s * s⁻¹) := by rw [hsc]
      _ = (s * g * s⁻¹) * (g⁻¹ * b) := by group
  rw [heq]
  exact Bs.mul_mem (Subgroup.mem_inf.mp hsg).1
    (Bs.mul_mem (Bs.inv_mem (Subgroup.mem_inf.mp hgE).1) hb)

theorem conj_mul_centralizer_eq {G : Type} [Group G] {X : Subgroup G} {g y c : G}
    (hgX : g ∈ X) (hc : c ∈ Subgroup.centralizer (X : Set G)) :
    g * (y * c) * g⁻¹ = g * y * g⁻¹ * c := by
  have h := Subgroup.mem_centralizer_iff.mp hc g hgX
  calc g * (y * c) * g⁻¹ = g * y * g⁻¹ * (g * c) * g⁻¹ := by group
    _ = g * y * g⁻¹ * (c * g) * g⁻¹ := by rw [h]
    _ = g * y * g⁻¹ * c := by group

open Subgroup in
theorem eqLocus_conj {X : Type} [Group X] (z : X) :
    (MulAut.conj z).toMonoidHom.eqLocus (MonoidHom.id X) = centralizer ({z} : Set X) := by
  ext x
  rw [mem_centralizer_singleton_iff]
  show z * x * z⁻¹ = x ↔ x * z = z * x
  rw [mul_inv_eq_iff_eq_mul, eq_comm]

theorem eq_of_mem_X_of_eps_eq {G H : Type} [Group G] [Group H]
    {Bs X : Subgroup G} (hZ : Subgroup.center ↥X = ⊥) (ε : ↥Bs →* H)
    (hker : ∀ b, ε b = 1 ↔ (b : G) ∈ Subgroup.centralizer (X : Set G))
    {b₁ b₂ : ↥Bs} (h₁ : (b₁ : G) ∈ X) (h₂ : (b₂ : G) ∈ X) (he : ε b₁ = ε b₂) : b₁ = b₂ := by
  have hmem : b₁ * b₂⁻¹ = 1 := by
    have hx : (((b₁ * b₂⁻¹ : ↥Bs) : G)) ∈ Subgroup.centralizer (X : Set G) := by
      rw [← hker]
      simp only [map_mul, map_inv, he, mul_inv_cancel]
    have hcenter : (⟨((b₁ * b₂⁻¹ : ↥Bs) : G), X.mul_mem h₁ (X.inv_mem h₂)⟩ : ↥X) ∈
        Subgroup.center ↥X := by
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      exact (Subgroup.mem_centralizer_iff.mp hx) (y : G) y.2
    rw [hZ, Subgroup.mem_bot] at hcenter
    refine Subtype.ext ?_
    simpa using congrArg Subtype.val hcenter
  calc b₁ = b₁ * b₂⁻¹ * b₂ := by group
    _ = b₂ := by rw [hmem]; simp

open scoped commutatorElement Pointwise in
theorem f13_comm_inv {G : Type} [Group G] (a b : G) : ⁅a, b⁆ = ⁅b, a⁆⁻¹ := by
  simp only [commutatorElement_def]; group

lemma f4e_commute_zpowers_of {W : Type} [CommGroup W] {g i : MulAut W}
    (hgi : g * i = i * g) {y : MulAut W} (hy : y ∈ Subgroup.zpowers i) :
    g * y = y * g := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact (show Commute g i from hgi).zpow_right n

theorem f4lm_map_centralizer {R R' : Type} [Group R] [Group R'] (φ : R ≃* R') (x : R) :
    (Subgroup.centralizer ({φ x} : Set R')).map φ.symm.toMonoidHom =
      Subgroup.centralizer ({x} : Set R) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y', hy', rfl⟩
    apply φ.injective
    simpa using hy'
  · intro h
    refine ⟨φ y, ?_, by simp⟩
    simpa using congrArg φ h

theorem ggKGOmM_map_conj_centralizer {G : Type} [Group G] (C : Set G) (g : G) :
    (Subgroup.centralizer C).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer ((MulAut.conj g) '' C) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ c ∈ C, c * y = y * c := Subgroup.mem_centralizer_iff.mp hy
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨c, hc, rfl⟩
    calc (g * c * g⁻¹) * (g * y * g⁻¹) = g * (c * y) * g⁻¹ := by group
      _ = g * (y * c) * g⁻¹ := by rw [hy' c hc]
      _ = (g * y * g⁻¹) * (g * c * g⁻¹) := by group
  · intro hx
    have hx' : ∀ c ∈ C, (g * c * g⁻¹) * x = x * (g * c * g⁻¹) := by
      intro c hc
      exact Subgroup.mem_centralizer_iff.mp hx (g * c * g⁻¹) ⟨c, hc, rfl⟩
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · change g⁻¹ * x * g ∈ Subgroup.centralizer C
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      have h := hx' c hc
      have h2 := congrArg (fun w => g⁻¹ * w * g) h
      simpa [mul_assoc] using h2
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group

theorem ggOuterInv_ker_eq_center_of_centralizer
    {U G : Type*} [Group U] [Group G] (ψ : U →* G)
    (hker : ψ.ker ≤ Subgroup.center U)
    (hC : Subgroup.centralizer (ψ.range : Set G) = ⊥) :
    ψ.ker = Subgroup.center U := by
  refine le_antisymm hker fun z hz => ?_
  rw [MonoidHom.mem_ker]
  have hcent : ψ z ∈ Subgroup.centralizer (ψ.range : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
  rw [hC, Subgroup.mem_bot] at hcent
  exact hcent

theorem gzNo_nonempty_centralizer_conj {G : Type*} [Group G] (n z : G) :
    Nonempty (Subgroup.centralizer ({z} : Set G) ≃*
      Subgroup.centralizer ({n * z * n⁻¹} : Set G)) := by
  have h : (Subgroup.centralizer ({z} : Set G)).map (MulAut.conj n).toMonoidHom =
      Subgroup.centralizer ({n * z * n⁻¹} : Set G) := by
    ext g
    rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
    constructor <;> intro hg
    · calc g * (n * z * n⁻¹) = n * (n⁻¹ * g * n * z) * n⁻¹ := by group
        _ = n * z * n⁻¹ * g := by rw [hg]; group
    · calc n⁻¹ * g * n * z = n⁻¹ * (g * (n * z * n⁻¹)) * n := by group
        _ = z * (n⁻¹ * g * n) := by rw [hg]; group
  exact ⟨((Subgroup.centralizer ({z} : Set G)).equivMapOfInjective (MulAut.conj n).toMonoidHom
    (MulAut.conj n).injective).trans (MulEquiv.subgroupCongr h)⟩

theorem inv_map_centralizer {A B : Type*} [Group A] [Group B] (e : A ≃* B) (s : A) :
    (Subgroup.centralizer ({s} : Set A)).map (e : A →* B) =
      Subgroup.centralizer ({e s} : Set B) := by
  ext b
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha.map (e : A →* B)
  · intro hb
    refine ⟨e.symm b, ?_, by simp⟩
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hb

open scoped commutatorElement in
theorem inv_mul_mul_eq_commutatorElement {G : Type*} [Group G] (x y : G) :
    (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
  simp [commutatorElement_def, mul_assoc]

theorem k1471n2_map_eq {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y') (S : Subgroup Y)
    (q : Y) :
    (S ⊓ Subgroup.centralizer ({q} : Set Y)).map e.toMonoidHom =
      S.map e.toMonoidHom ⊓ Subgroup.centralizer ({e q} : Set Y') := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyS, hyc⟩, rfl⟩
    refine ⟨⟨y, hyS, rfl⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    have h := (Subgroup.mem_centralizer_singleton_iff.1 hyc).eq
    show e y * e q = e q * e y
    simpa only [map_mul] using congrArg e h
  · rintro ⟨⟨y, hyS, rfl⟩, hxc⟩
    refine ⟨y, ⟨hyS, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, rfl⟩
    have h := (Subgroup.mem_centralizer_singleton_iff.1 hxc).eq
    apply e.injective
    rw [map_mul, map_mul]
    exact h

theorem k328r4g_map_cent {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (s : G)
    (s' : G') (hs : φ s = s') :
    (Subgroup.centralizer {s}).map φ ≤ Subgroup.centralizer {s'} := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : Commute x s := Subgroup.mem_centralizer_singleton_iff.1 hx
  rw [← hs]
  exact Subgroup.mem_centralizer_singleton_iff.2 (hx'.map φ)

theorem k328r4p_centralizer_zpowers_eq {G : Type} [Group G] (H : Subgroup G) (z₀ : G)
    (hz₀ : z₀ ∈ H) :
    Subgroup.centralizer ((Subgroup.zpowers (⟨z₀, hz₀⟩ : H) : Subgroup H) : Set H) =
      (H ⊓ Subgroup.centralizer {z₀}).subgroupOf H := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨x.2, fun y hy => ?_⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact congrArg Subtype.val (h _ (Subgroup.mem_zpowers _))
  · rintro ⟨-, h⟩ y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hc : Commute (⟨z₀, hz₀⟩ : H) x := Subtype.ext (h z₀ rfl)
    exact (hc.zpow_left k).eq

lemma k329o3f_centralizer_map {G H : Type} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Injective φ) (x : G) :
    (Subgroup.centralizer ({x} : Set G)).map φ =
      Subgroup.centralizer ({φ x} : Set H) ⊓ φ.range := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range,
    Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨by rw [← map_mul, ← map_mul, hh], ⟨h, rfl⟩⟩
  · rintro ⟨hy, ⟨h, rfl⟩⟩
    refine ⟨h, ?_, rfl⟩
    apply hφ
    rw [map_mul, map_mul]
    exact hy

theorem k329pc_mem_centralizer_subtype {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (x a : G) :
    a ∈ Subgroup.centralizer ({x} : Set G) ↔
      f a ∈ Subgroup.centralizer ({(f x)} : Set H) := by
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => h.map f, fun h => Commute.of_map (f := f) hf h⟩

theorem k_normalizer_inf {Ω : Type} [Group Ω] {K : Subgroup Ω} {y b : Ω}
    (hbK : b ∈ Subgroup.normalizer (K : Set Ω)) (hby : Commute b y) :
    b ∈ Subgroup.normalizer ((K ⊓ Subgroup.centralizer ({y} : Set Ω) : Subgroup Ω) : Set Ω) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hK' := (Subgroup.mem_normalizer_iff.1 hbK) h
  rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  have hc : Commute (b * h * b⁻¹) y ↔ Commute h y := by
    constructor
    · intro H
      have H' : Commute (b⁻¹ * (b * h * b⁻¹) * b) y := (hby.inv_left.mul_left H).mul_left hby
      have e : b⁻¹ * (b * h * b⁻¹) * b = h := by group
      rw [e] at H'
      exact H'
    · intro H
      exact ((hby.mul_left H).mul_left hby.inv_left)
  change h ∈ K ∧ Commute h y ↔ b * h * b⁻¹ ∈ K ∧ Commute (b * h * b⁻¹) y
  rw [hc]
  exact and_congr hK' Iff.rfl

open scoped commutatorElement in
theorem l02qt1_commutatorElement_mul_right_center {X : Type*} [Group X] {x y z : X}
    (_hy : ⁅x, y⁆ ∈ Subgroup.center X) (hz : ⁅x, z⁆ ∈ Subgroup.center X) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have h1 : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
  have h2 : x * z * x⁻¹ = ⁅x, z⁆ * z := by rw [commutatorElement_def]; group
  have h3 : y * ⁅x, z⁆ * y⁻¹ = ⁅x, z⁆ := by
    rw [Subgroup.mem_center_iff.mp hz y]
    group
  calc
    ⁅x, y * z⁆ = (x * y * x⁻¹) * (x * z * x⁻¹) * (z⁻¹ * y⁻¹) := by
      rw [commutatorElement_def, mul_inv_rev]; group
    _ = (⁅x, y⁆ * y) * (⁅x, z⁆ * z) * (z⁻¹ * y⁻¹) := by rw [h1, h2]
    _ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [h3]

theorem l937z_df_centralizer_subgroupOf {G : Type*} [Group G] (J L : Subgroup G)
    (hJL : J ≤ L) :
    Subgroup.centralizer ((J.subgroupOf L : Subgroup ↥L) : Set ↥L) =
      (Subgroup.centralizer (J : Set G)).subgroupOf L := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hy z hz
    exact congrArg Subtype.val (hy ⟨z, hJL hz⟩ (Subgroup.mem_subgroupOf.mpr hz))
  · intro hy z hz
    exact Subtype.ext (hy z (Subgroup.mem_subgroupOf.mp hz))

theorem le_centralizer_of_forall_commute {R : Type*} [Group R] {X Y : Subgroup R}
    (h : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) : X ≤ Subgroup.centralizer (Y : Set R) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact (h x hx y hy).symm

theorem le_centralizer_self_of_isCyclic {G : Type*} [Group G] {Y : Subgroup G}
    (hYc : IsCyclic ↥Y) : Y ≤ Subgroup.centralizer (Y : Set G) := by
  have hYcI : IsCyclic ↥Y := hYc
  let hComm : CommGroup ↥Y := IsCyclic.commGroup
  intro a ha
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  exact (congrArg Subtype.val (mul_comm (⟨a, ha⟩ : ↥Y) ⟨b, hb⟩)).symm

theorem le_normalizer_cent {Y : Type} [Group Y] (J : Subgroup Y) :
    J ≤ Subgroup.normalizer (Subgroup.centralizer (J : Set Y) : Set Y) :=
  (Subgroup.le_centralizer_iff.mpr le_rfl).trans (Subgroup.centralizer_le_normalizer _)

theorem le_normalizer_of_le_centralizer' {H : Type*} [Group H] {S T : Subgroup H}
    (h : S ≤ Subgroup.centralizer (T : Set H)) : S ≤ Subgroup.normalizer (T : Set H) := by
  intro x hx
  have hc : ∀ x ∈ S, ∀ z ∈ T, x * z * x⁻¹ = z := fun x hx z hz => by
    rw [← (Subgroup.mem_centralizer_iff.mp (h hx) z hz), mul_inv_cancel_right]
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    rw [hc x hx y hy]
    exact hy
  · intro hy
    have h1 := hc x⁻¹ (S.inv_mem hx) _ hy
    rw [show x⁻¹ * (x * y * x⁻¹) * x⁻¹⁻¹ = y by group] at h1
    rw [h1]
    exact hy

open scoped commutatorElement in
theorem lemma4_1a {G : Type*} [Group G] (n m : G) : ⁅n, m⁆ = ⁅m, n⁆⁻¹ := by
  rw [← inv_inv ⁅n, m⁆, commutatorElement_inv]

theorem map_conj_centralizer_singleton_fusion {X : Type*} [Group X] (g t : X) :
    (Subgroup.centralizer ({t} : Set X)).map (MulAut.conj g) =
      Subgroup.centralizer ({g * t * g⁻¹} : Set X) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (g * y * g⁻¹) ∈ Subgroup.centralizer ({g * t * g⁻¹} : Set X)
    have hy' : y * t = t * y := Subgroup.mem_centralizer_singleton_iff.mp hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      calc g * y * g⁻¹ * (g * t * g⁻¹) = g * (y * t) * g⁻¹ := by group
        _ = g * (t * y) * g⁻¹ := by rw [hy']
        _ = (g * t * g⁻¹) * (g * y * g⁻¹) := by group)
  · intro x hx
    have hx' : x * (g * t * g⁻¹) = (g * t * g⁻¹) * x :=
      Subgroup.mem_centralizer_singleton_iff.mp hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · change (g⁻¹ * x * g) ∈ Subgroup.centralizer ({t} : Set X)
      exact Subgroup.mem_centralizer_singleton_iff.mpr (by
        calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx']
          _ = t * (g⁻¹ * x * g) := by group)
    · change g * (g⁻¹ * x * g) * g⁻¹ = x
      group

theorem map_conj_inv_centralizer_inf {G : Type*} [Group G] {P : Subgroup G} {k y : G}
    (hk : k ∈ P) :
    (Subgroup.centralizer ({k * y * k⁻¹} : Set G) ⊓ P).map (MulAut.conj k⁻¹).toMonoidHom =
      Subgroup.centralizer ({y} : Set G) ⊓ P := by
  ext z
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨w, ⟨hwc, hwP⟩, rfl⟩
    refine ⟨?_, P.mul_mem (P.mul_mem (P.inv_mem hk) hwP) hk⟩
    calc k⁻¹ * w * k * y = k⁻¹ * (w * (k * y * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * y * k⁻¹) * w) * k := by rw [hwc]
      _ = y * (k⁻¹ * w * k) := by group
  · rintro ⟨hzc, hzP⟩
    refine ⟨k * z * k⁻¹, ⟨?_, P.mul_mem (P.mul_mem hk hzP) (P.inv_mem hk)⟩, by group⟩
    calc k * z * k⁻¹ * (k * y * k⁻¹) = k * (z * y) * k⁻¹ := by group
      _ = k * (y * z) * k⁻¹ := by rw [hzc]
      _ = k * y * k⁻¹ * (k * z * k⁻¹) := by group

open scoped commutatorElement in
open Subgroup in
lemma map_conj_zpowers_le {G : Type} [Group G] {x u : G}
    (h : x * u * x⁻¹ ∈ zpowers u) : (zpowers u).map (MulAut.conj x) ≤ zpowers u := by
  rw [Subgroup.zpowers_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
  rintro y ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff] at hz
  rw [hz]
  simpa [MulAut.conj_apply, Subgroup.zpowers_eq_closure] using h

theorem map_le_centralizer_map_of_le {G H : Type*} [Group G] [Group H] (f : G →* H)
    {A X : Subgroup G} (hA : A ≤ Subgroup.centralizer (X : Set G)) :
    A.map f ≤ Subgroup.centralizer ((X.map f : Subgroup H) : Set H) := by
  rw [Subgroup.coe_map]
  exact (Subgroup.map_mono hA).trans (Subgroup.map_centralizer_le_centralizer_image _ f)

theorem map_subgroupOf_inf_normalizerMonoidHom_eq_of_mem {G : Type} [Group G] {S Ls : Subgroup G}
    (hSL : S ≤ Subgroup.normalizer (Ls : Set G)) {s : G} (hs : s ∈ S) :
    ((S ⊓ Ls).subgroupOf Ls).map (Ls.normalizerMonoidHom ⟨s, hSL hs⟩).toMonoidHom =
      (S ⊓ Ls).subgroupOf Ls := by
  have hsN : s ∈ Subgroup.normalizer ((S ⊓ Ls : Subgroup G) : Set G) :=
    Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer hs, hSL hs⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (Subgroup.mem_normalizer_iff.mp hsN (y : G)).1
      (Subgroup.mem_subgroupOf.mp hy)
    exact Subgroup.mem_subgroupOf.mpr (by
      simpa only [MulEquiv.coe_toMonoidHom,
        Subgroup.normalizerMonoidHom_apply_apply_coe] using h)
  · intro hx
    have hsinvN := Subgroup.inv_mem _ hsN
    have hsinvL := Subgroup.inv_mem _ (hSL hs)
    have hmem := (Subgroup.mem_normalizer_iff.mp hsinvN (x : G)).1 hx
    have hmemL := (Subgroup.mem_normalizer_iff.mp hsinvL (x : G)).1 x.2
    refine ⟨⟨s⁻¹ * (x : G) * (s⁻¹)⁻¹, hmemL⟩, Subgroup.mem_subgroupOf.mpr hmem, ?_⟩
    apply Subtype.ext
    simpa only [MulEquiv.coe_toMonoidHom,
      Subgroup.normalizerMonoidHom_apply_apply_coe] using
      (show s * (s⁻¹ * (x : G) * (s⁻¹)⁻¹) * s⁻¹ = (x : G) by group)

open Subgroup in
theorem mem_cent_of_comm {G : Type} [Group G] {r x : G} (h : x * r = r * x) :
    x ∈ centralizer ({r} : Set G) := by
  rw [mem_centralizer_iff]
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  rw [ha]
  exact h.symm

theorem mem_centralizer_inv_mul_of_conj_eq {G : Type} [Group G] {X : Subgroup G} {b k : G}
    (h : ∀ l ∈ X, b * l * b⁻¹ = k * l * k⁻¹) :
    k⁻¹ * b ∈ Subgroup.centralizer (X : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  calc l * (k⁻¹ * b) = k⁻¹ * (k * l * k⁻¹ * b) := by group
    _ = k⁻¹ * (b * l) := by rw [← h l hl]; group
    _ = k⁻¹ * b * l := by group

theorem mem_normalizer_of_le_centralizer_singleton {G : Type*} [Group G] {S : Subgroup G} {y : G}
    (hC : S ≤ Subgroup.centralizer ({y} : Set G)) :
    y ∈ Subgroup.normalizer (S : Set G) := by
  have hCy : ∀ k ∈ S, y * k * y⁻¹ = k := by
    intro k hk
    have hck : k * y = y * k := Subgroup.mem_centralizer_singleton_iff.mp (hC hk)
    rw [← hck, mul_inv_cancel_right]
  have hCy' : ∀ k ∈ S, y⁻¹ * k * y = k := by
    intro k hk
    calc y⁻¹ * k * y = y⁻¹ * (y * k * y⁻¹) * y := by rw [hCy k hk]
      _ = k := by group
  rw [Subgroup.mem_normalizer_iff]
  intro s
  show s ∈ S ↔ y * s * y⁻¹ ∈ S
  constructor
  · intro hs
    rw [hCy s hs]
    exact hs
  · intro hs
    have h2 : y * s * y⁻¹ = s := by
      rw [← hCy' _ hs]
      group
    rw [h2] at hs
    exact hs

theorem mem_range_of_mul_mem_centralizer {U G : Type*} [Group U] [Group G] {ψ : U →* G}
    (hC : Subgroup.centralizer (ψ.range : Set G) = ⊥) {y g : G} (hg : g ∈ ψ.range)
    (hyg : y * g ∈ Subgroup.centralizer (ψ.range : Set G)) : y ∈ ψ.range := by
  rw [hC, Subgroup.mem_bot] at hyg
  rw [eq_inv_of_mul_eq_one_left hyg]
  exact ψ.range.inv_mem hg

open scoped Matrix commutatorElement in
theorem n3_commutator_central {G : Type*} [Group G] {H : Subgroup G} {z a b : G}
    (hz : ∀ y ∈ H, z * y = y * z) (ha : a ∈ H) (hb : b ∈ H) : ⁅z * a, b⁆ = ⁅a, b⁆ := by
  have h1 := hz (a * b * a⁻¹) (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
  rw [commutatorElement_def, commutatorElement_def]
  calc z * a * b * (z * a)⁻¹ * b⁻¹ = z * (a * b * a⁻¹) * z⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * z * z⁻¹ * b⁻¹ := by rw [h1]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
lemma nbrPSL_commutatorElement_mul_central_left {U : Type} [Group U]
    {c : U} (hc : c ∈ Subgroup.center U) (g h : U) : ⁅g * c, h⁆ = ⁅g, h⁆ := by
  have e : c * h * c⁻¹ = h := by
    rw [← Subgroup.mem_center_iff.mp hc h, mul_inv_cancel_right]
  simp only [commutatorElement_def, mul_inv_rev]
  calc g * c * h * (c⁻¹ * g⁻¹) * h⁻¹ = g * (c * h * c⁻¹) * g⁻¹ * h⁻¹ := by group
    _ = g * h * g⁻¹ * h⁻¹ := by rw [e]

open scoped commutatorElement in
lemma nbrPSL_commutatorElement_mul_central_right {Q : Type} [Group Q] {z : Q}
    (hz : z ∈ Subgroup.center Q) (a b : Q) : ⁅a, b * z⁆ = ⁅a, b⁆ := by
  have hza : z * a⁻¹ * z⁻¹ = a⁻¹ := by
    rw [← Subgroup.mem_center_iff.mp hz a⁻¹, mul_inv_cancel_right]
  calc ⁅a, b * z⁆ = a * b * (z * a⁻¹ * z⁻¹) * b⁻¹ := by
        simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = ⁅a, b⁆ := by rw [hza, commutatorElement_def]

open Subgroup in
theorem normal_subgroupOf_zpowers_centralizer {G : Type} [Group G] (z : G) :
    ((zpowers z).subgroupOf (centralizer ({z} : Set G))).Normal := by
  have hzH : zpowers z ≤ centralizer ({z} : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  refine (Subgroup.normal_subgroupOf_iff hzH).mpr ?_
  intro a b ha hb
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hcomm : Commute b z := Subgroup.mem_centralizer_singleton_iff.mp hb
  have hcz : b * z ^ n = z ^ n * b := hcomm.zpow_right n
  have h1 : b * z ^ n * b⁻¹ = z ^ n := by
    rw [hcz, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, h1.symm⟩

theorem normalizerConj_pow_three {G : Type} [Group G] {N : Subgroup G} {c : G}
    (hc : c ∈ Subgroup.normalizer (N : Set G)) (h3 : c ^ 3 = 1) :
    N.normalizerMonoidHom ⟨c, hc⟩ ^ 3 = 1 := by
  rw [← map_pow]
  have h : (⟨c, hc⟩ : Subgroup.normalizer (N : Set G)) ^ 3 = 1 := Subtype.ext (by simpa using h3)
  rw [h, map_one]

theorem om8_centralizer_inf_eq {G : Type} [Group G] {L D : Subgroup G} {x y e : G}
    {k : ℕ} (hD : D = Subgroup.closure ({x, y} : Set G)) (hy : y = e * x ^ k)
    (hLx : L ≤ Subgroup.centralizer ({x} : Set G)) (_heL : e ∈ L) :
    L ⊓ Subgroup.centralizer (D : Set G) = L ⊓ Subgroup.centralizer ({e} : Set G) := by
  apply le_antisymm
  · rintro l ⟨hlL, hlD⟩
    refine ⟨hlL, ?_⟩
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    have hly : l * y = y * l := by
      have h1 : l ∈ Subgroup.centralizer ({x, y} : Set G) := by
        rwa [hD, Subgroup.centralizer_closure] at hlD
      exact (Subgroup.mem_centralizer_iff.mp h1 y (by simp)).symm
    have hlx : l * x = x * l := Subgroup.mem_centralizer_singleton_iff.mp (hLx hlL)
    have he_eq : e = y * (x ^ k)⁻¹ := by rw [hy]; group
    rw [he_eq]
    exact (show Commute l y from hly).mul_right
      (((show Commute l x from hlx).pow_right k).inv_right)
  · rintro l ⟨hlL, hle⟩
    refine ⟨hlL, ?_⟩
    rw [hD, Subgroup.centralizer_closure]
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro g hg
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hgx | hgy
    · rw [hgx]
      exact (Subgroup.mem_centralizer_singleton_iff.mp (hLx hlL)).symm
    · rw [hgy]
      have hle' : l * e = e * l := Subgroup.mem_centralizer_singleton_iff.mp hle
      have hlx : l * x = x * l := Subgroup.mem_centralizer_singleton_iff.mp (hLx hlL)
      have hly : l * y = y * l := by
        rw [hy]
        exact (show Commute l e from hle').mul_right ((show Commute l x from hlx).pow_right k)
      exact hly.symm

theorem p34_mem_normalizer_centralizer_of_le {G : Type} [Group G]
    {D : Subgroup G} {g : G} (hg : g ∈ Subgroup.centralizer (D : Set G)) :
    g ∈ Subgroup.normalizer (Subgroup.centralizer (D : Set G) : Set G) :=
  Subgroup.le_normalizer hg

open scoped commutatorElement in
lemma qTwoLMDivCoordInner_lift_commutator_hom {H : Type} [Group H]
    (x : H) (hcen : ∀ y : H, ⁅x, y⁆ ∈ Subgroup.center H) :
    ∃ φ : H →* Subgroup.center H, ∀ y : H, (φ y : H) = ⁅x, y⁆ := by
  refine ⟨MonoidHom.mk' (fun y => ⟨⁅x, y⁆, hcen y⟩) (fun y z => Subtype.ext ?_), fun y => rfl⟩
  show ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆
  have hc : y * ⁅x, z⁆ * y⁻¹ = ⁅x, z⁆ := by
    rw [Subgroup.mem_center_iff.1 (hcen z) y, mul_inv_cancel_right]
  calc ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [hc]

theorem qtwoDB7_a1_centralizer_subgroupOf {G : Type*} [Group G] (H : Subgroup G)
    (y : ↥H) :
    (Subgroup.centralizer ({(y : G)} : Set G)).subgroupOf H =
      Subgroup.centralizer ({y} : Set ↥H) := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

lemma r891_centralizer_map_conj {G : Type} [Group G] {c z : G} {R : Subgroup G}
    (h : R ≤ Subgroup.centralizer ({c * z * c⁻¹} : Set G)) :
    R.map (MulAut.conj c⁻¹).toMonoidHom ≤ Subgroup.centralizer ({z} : Set G) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.1 hs
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hr' := Subgroup.mem_centralizer_singleton_iff.1 (h hr)
  have hc := congrArg (fun t => c⁻¹ * t * c) hr'
  simpa [commute_iff_eq, MulAut.conj_apply, mul_assoc] using hc

theorem r90e1_zpowers_fix {G M : Type} [Group G] [Group M] (t : G)
    (ψ : ↥(Subgroup.zpowers t) →* MulAut M) {q : M}
    (h : ψ ⟨t, Subgroup.mem_zpowers t⟩ q = q) (a : ↥(Subgroup.zpowers t)) : ψ a q = q := by
  let S : Subgroup ↥(Subgroup.zpowers t) := (MulAction.stabilizer (MulAut M) q).comap ψ
  have htS : (⟨t, Subgroup.mem_zpowers t⟩ : ↥(Subgroup.zpowers t)) ∈ S := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAut.smul_def]
    exact h
  have hzS : Subgroup.zpowers (⟨t, Subgroup.mem_zpowers t⟩ : ↥(Subgroup.zpowers t)) ≤ S :=
    Subgroup.zpowers_le.mpr htS
  have haz : a ∈ Subgroup.zpowers (⟨t, Subgroup.mem_zpowers t⟩ : ↥(Subgroup.zpowers t)) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩
  have := hzS haz
  rwa [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAut.smul_def] at this

lemma s16e_twoA_cent_subgroupOf {Γ : Type} [Group Γ] {X H : Subgroup Γ} (hH : H ≤ X) :
    (X ⊓ Subgroup.centralizer (H : Set Γ)).subgroupOf X =
      Subgroup.centralizer ((H.subgroupOf X : Subgroup ↥X) : Set ↥X) := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨-, hc⟩ h hh
    exact Subtype.ext (hc (h : Γ) hh)
  · intro hc
    exact ⟨x.2, fun h hh => congrArg Subtype.val (hc ⟨h, hH hh⟩ hh)⟩

open Subgroup in
theorem sec8s_conj_comm {G : Type} [Group G] {t z s g : G} {S : Subgroup G}
    (hSt : S ≤ centralizer ({t} : Set G)) (hcentral : ∀ s ∈ S, s * z = z * s)
    (htz : g⁻¹ * t * g = t * z) (hs : s ∈ S) :
    (g * s * g⁻¹) * t = t * (g * s * g⁻¹) := by
  have hst : s * t = t * s := Subgroup.mem_centralizer_singleton_iff.mp (hSt hs)
  have hsz : s * z = z * s := hcentral s hs
  have ht' : g * (t * z) * g⁻¹ = t := by rw [← htz]; group
  calc (g * s * g⁻¹) * t
      = (g * s * g⁻¹) * (g * (t * z) * g⁻¹) := by rw [ht']
    _ = g * (s * (t * z)) * g⁻¹ := by group
    _ = g * ((s * t) * z) * g⁻¹ := by group
    _ = g * ((t * s) * z) * g⁻¹ := by rw [hst]
    _ = g * (t * (s * z)) * g⁻¹ := by group
    _ = g * (t * (z * s)) * g⁻¹ := by rw [hsz]
    _ = g * ((t * z) * s) * g⁻¹ := by group
    _ = (g * (t * z) * g⁻¹) * (g * s * g⁻¹) := by group
    _ = t * (g * s * g⁻¹) := by rw [ht']

open scoped commutatorElement Pointwise in
theorem seven_eight_core_pre_inv_commutator_self {Q : Type} [Group Q] {a x : Q}
    (ha : a * a = 1) : a * ⁅x, a⁆ * a⁻¹ = ⁅x, a⁆⁻¹ := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  rw [commutatorElement_def, hai]
  have hL : a * (x * a * x⁻¹ * a) * a = a * x * a * x⁻¹ := by
    rw [show a * (x * a * x⁻¹ * a) * a = a * x * a * x⁻¹ * (a * a) by group, ha, mul_one]
  have hR : (x * a * x⁻¹ * a)⁻¹ = a * x * a * x⁻¹ := by
    rw [show (x * a * x⁻¹ * a)⁻¹ = a⁻¹ * x * a⁻¹ * x⁻¹ by group, hai]
  rw [hL, hR]

theorem subgroupOf_normalizer_not_le_centralizer {X : Type} [Group X] {S L : Subgroup X}
    (hSL : ¬ S ≤ Subgroup.centralizer (L : Set X))
    (hSN : S ≤ Subgroup.normalizer (L : Set X)) :
    ¬ S.subgroupOf (Subgroup.normalizer (L : Set X)) ≤
      Subgroup.centralizer ((L.subgroupOf (Subgroup.normalizer (L : Set X))) :
        Set (Subgroup.normalizer (L : Set X))) := by
  let X' : Subgroup X := Subgroup.normalizer (L : Set X)
  have hLX' : L ≤ X' := Subgroup.le_normalizer
  have hSX' : S ≤ X' := hSN
  change ¬ S.subgroupOf X' ≤
    Subgroup.centralizer ((L.subgroupOf X' : Subgroup X') : Set X')
  intro hSC
  apply hSL
  intro s hs
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  have hs' : (⟨s, hSX' hs⟩ : X') ∈ S.subgroupOf X' := hs
  have hcent := Subgroup.mem_centralizer_iff.mp (hSC hs')
    (⟨l, hLX' hl⟩ : X') hl
  exact congrArg Subtype.val hcent

open scoped commutatorElement in
open Subgroup in
lemma sw_mem_cent_coe {G : Type} [Group G] {L : Subgroup G} {z : G} (hz : z ∈ L)
    {c : ↥L} (h : c ∈ centralizer ({(⟨z, hz⟩ : ↥L)} : Set ↥L)) :
    (c : G) ∈ L ⊓ centralizer ({z} : Set G) := by
  refine ⟨c.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  have h1 : c * (⟨z, hz⟩ : ↥L) = (⟨z, hz⟩ : ↥L) * c :=
    Subgroup.mem_centralizer_singleton_iff.mp h
  exact (congrArg Subtype.val h1).symm

theorem sympMinus_map_conj_centralizer {G : Type*} [Group G] (g a : G) :
    (Subgroup.centralizer ({g * a * g⁻¹} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom
      = Subgroup.centralizer ({a} : Set G) := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hy ⊢
    change (MulAut.conj g⁻¹) y * a = a * (MulAut.conj g⁻¹) y
    rw [MulAut.conj_apply]
    calc g⁻¹ * y * g⁻¹⁻¹ * a = g⁻¹ * (y * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * a * g⁻¹) * y) * g := by rw [hy]
      _ = a * (g⁻¹ * y * g⁻¹⁻¹) := by group
  · intro hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    refine ⟨g * x * g⁻¹, ?_, ?_⟩
    · rw [Subgroup.mem_centralizer_singleton_iff]
      calc g * x * g⁻¹ * (g * a * g⁻¹) = g * (x * a) * g⁻¹ := by group
        _ = g * (a * x) * g⁻¹ := by rw [hx]
        _ = g * a * g⁻¹ * (g * x * g⁻¹) := by group
    · change (MulAut.conj g⁻¹) (g * x * g⁻¹) = x
      rw [MulAut.conj_apply]
      group

open scoped commutatorElement in
lemma triD4Line_commutatorElement_prod {M N : Type*} [Group M] [Group N]
    (a₁ a₂ : M) (b₁ b₂ : N) :
    ⁅(a₁, b₁), (a₂, b₂)⁆ = (⁅a₁, a₂⁆, ⁅b₁, b₂⁆) := by
  rw [commutatorElement_def, commutatorElement_def]
  rfl

theorem typeP_mem_normalizer_singleton_of_mem_centralizer_singleton
    {G : Type u} [Group G] {a c : G}
    (hc : c ∈ Subgroup.centralizer ({a} : Set G)) :
    c ∈ Subgroup.normalizer ({a} : Set G) := by
  have hcomm : c * a = a * c :=
    Subgroup.mem_centralizer_singleton_iff.mp hc
  have hfix : c * a * c⁻¹ = a := by
    calc
      c * a * c⁻¹ = a * c * c⁻¹ := by rw [hcomm]
      _ = a := by simp [mul_assoc]
  change ∀ y : G, y ∈ ({a} : Set G) ↔ c * y * c⁻¹ ∈ ({a} : Set G)
  intro y
  constructor
  · intro hy
    have hy_eq : y = a := by simpa using hy
    simp [hy_eq, hfix]
  · intro hy
    have hy_eq : c * y * c⁻¹ = a := by simpa using hy
    have hfix_inv : c⁻¹ * a * c = a := by
      have h := congrArg (fun z : G => c⁻¹ * z * c) hfix
      simpa [mul_assoc] using h.symm
    have hy_a : y = a := by
      calc
        y = c⁻¹ * (c * y * c⁻¹) * c := by group
        _ = c⁻¹ * a * c := by rw [hy_eq]
        _ = a := hfix_inv
    simp [hy_a]

open scoped commutatorElement in
open Subgroup in
theorem uct_commutator_mul_central {G : Type} [Group G] {z w : G}
    (hz : z ∈ Subgroup.center G) (hw : w ∈ Subgroup.center G) (a b : G) :
    ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have hzc : Commute z b := (Subgroup.mem_center_iff.mp hz b).symm
  have hzw : Commute z w := (Subgroup.mem_center_iff.mp hz w).symm
  have haw : Commute a w := Subgroup.mem_center_iff.mp hw a
  have hz1 : ⁅z, b * w⁆ = 1 := (hzc.mul_right hzw).commutator_eq
  have hw1 : ⁅a, w⁆ = 1 := haw.commutator_eq
  rw [commutatorElement_mul_left_eq_conj_mul, hz1,
    commutatorElement_mul_right_eq_mul_conj, hw1]
  group

lemma w1369_s16h_cent_comm {Q : Type} [CommGroup Q] {Λ : Subgroup (MulAut Q)}
    {c : MulAut Q} (hc : c ∈ Subgroup.centralizer (Λ : Set (MulAut Q))) :
    ∀ g ∈ Λ, ∀ x, c (g x) = g (c x) := by
  intro g hg x
  have h := Subgroup.mem_centralizer_iff.mp hc g hg
  exact (congrArg (fun f : MulAut Q => f x) h).symm

open scoped commutatorElement in
theorem w16g_conj_commutator_self_inv {A : Type*} [Group A] {t a : A}
    (htt : t * t = 1) : t * ⁅a, t⁆ * t⁻¹ = ⁅a, t⁆⁻¹ := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left htt
  have h1 : t * ⁅a, t⁆ * t⁻¹ = t * a * t * a⁻¹ := by
    rw [commutatorElement_def, htinv]
    calc t * (a * t * a⁻¹ * t) * t = (t * a * t * a⁻¹) * (t * t) := by group
      _ = (t * a * t * a⁻¹) * 1 := by rw [htt]
      _ = t * a * t * a⁻¹ := mul_one _
  have h2 : ⁅a, t⁆⁻¹ = t * a * t * a⁻¹ := by
    rw [commutatorElement_inv, commutatorElement_def, htinv]
  rw [h1, h2]

open scoped commutatorElement Pointwise in
theorem w183_commutator_mul_center {G : Type} [Group G] {z z' a b : G}
    (hz : z ∈ Subgroup.center G) (hz' : z' ∈ Subgroup.center G) :
    ⁅a * z, b * z'⁆ = ⁅a, b⁆ := by
  have hz1 : ⁅z, b * z'⁆ = 1 :=
    Commute.commutator_eq ((Subgroup.mem_center_iff.mp hz (b * z')).symm)
  have hz2 : ⁅a, z'⁆ = 1 :=
    Commute.commutator_eq (Subgroup.mem_center_iff.mp hz' a)
  rw [commutatorElement_mul_left_eq_conj_mul, hz1,
    commutatorElement_mul_right_eq_mul_conj, hz2]
  group

lemma wcgapsf_map_inf_centralizer_of_injOn {G₀ G : Type} [Group G₀] [Group G]
    (α : G₀ →* G) (P : Subgroup G₀)
    (hinj : ∀ x ∈ P, ∀ y ∈ P, α x = α y → x = y) :
    (P ⊓ Subgroup.centralizer (P : Set G₀)).map α =
      P.map α ⊓ Subgroup.centralizer ((P.map α : Subgroup G) : Set G) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hs
    obtain ⟨hzP, hzc⟩ := Subgroup.mem_inf.mp hz
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_map.mpr ⟨z, hzP, rfl⟩, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro s' hs'
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hs'
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hzc t ht]
  · intro s hs
    obtain ⟨hsS, hsc⟩ := Subgroup.mem_inf.mp hs
    obtain ⟨z, hzP, rfl⟩ := Subgroup.mem_map.mp hsS
    refine Subgroup.mem_map.mpr ⟨z, Subgroup.mem_inf.mpr ⟨hzP, ?_⟩, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    have hcomm := Subgroup.mem_centralizer_iff.mp hsc (α t)
      (Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)
    have hker : α (z * t * z⁻¹ * t⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      rw [← hcomm]
      group
    have hmem : z * t * z⁻¹ * t⁻¹ ∈ P :=
      P.mul_mem (P.mul_mem (P.mul_mem hzP ht) (P.inv_mem hzP)) (P.inv_mem ht)
    have h1 : z * t * z⁻¹ * t⁻¹ = 1 :=
      hinj _ hmem 1 P.one_mem (by simpa using hker)
    have ht1 : z * t * z⁻¹ = t := by
      have := congrArg (· * t) h1
      simpa [mul_assoc] using this
    have hzt : z * t = t * z := by
      have := congrArg (· * z) ht1
      simpa [mul_assoc] using this
    exact hzt.symm

theorem xi1115_centralizer_conj_eq
    {G : Type*} [Group G] (x g : G) :
    Subgroup.centralizer ({g * x * g⁻¹} : Set G) =
      (Subgroup.centralizer ({x} : Set G)).map
        (MulAut.conj g).toMonoidHom := by
  apply le_antisymm
  · intro y hy
    let z : G := g⁻¹ * y * g
    have hycomm : y * (g * x * g⁻¹) = (g * x * g⁻¹) * y :=
      Subgroup.mem_centralizer_singleton_iff.mp hy
    have hzcomm : z * x = x * z := by
      dsimp [z]
      calc
        (g⁻¹ * y * g) * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * x * g⁻¹) * y) * g := by rw [hycomm]
        _ = x * (g⁻¹ * y * g) := by group
    refine ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hzcomm, ?_⟩
    dsimp [z]
    group
  · rintro y ⟨z, hz, rfl⟩
    have hzcomm : z * x = x * z :=
      Subgroup.mem_centralizer_singleton_iff.mp hz
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change (g * z * g⁻¹) * (g * x * g⁻¹) =
      (g * x * g⁻¹) * (g * z * g⁻¹)
    calc
      (g * z * g⁻¹) * (g * x * g⁻¹) = g * (z * x) * g⁻¹ := by group
      _ = g * (x * z) * g⁻¹ := by rw [hzcomm]
      _ = (g * x * g⁻¹) * (g * z * g⁻¹) := by group

open scoped commutatorElement in
lemma y7bfd_conj_eq {Γ : Type} [Group Γ] {x h : Γ} :
    h * x * h⁻¹ = ⁅x, h⁆⁻¹ * x := by
  rw [commutatorElement_def]
  group

theorem zjr_centralizer_le_of_mem_zpowers {X : Type*} [Group X] {u v : X}
    (hv : v ∈ Subgroup.zpowers u) :
    Subgroup.centralizer ({u} : Set X) ≤ Subgroup.centralizer ({v} : Set X) := by
  rw [← Subgroup.centralizer_closure ({u} : Set X),
    ← Subgroup.centralizer_closure ({v} : Set X),
    ← Subgroup.zpowers_eq_closure u, ← Subgroup.zpowers_eq_closure v]
  exact Subgroup.centralizer_le (fun x hx => Subgroup.zpowers_le.mpr hv hx)

section

open Subgroup
variable {G : Type u} [Group G]

end

section

open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem commutative_subgroup_le_centralizer {P A : Subgroup G} (hP : IsMulCommutative ↥P)
    (hAP : A ≤ P) : P ≤ centralizer (A : Set G) := by
  intro x hx
  refine mem_centralizer_iff.2 fun a ha => ?_
  have := hP.is_comm.comm (⟨a, hAP ha⟩ : ↥P) ⟨x, hx⟩
  simpa using congrArg Subtype.val this

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_centralizer_of_mem_isCyclic {Z : Subgroup G} (hZ : IsCyclic ↥Z) {x : G}
    (hx : x ∈ Z) : Z ≤ centralizer ({x} : Set G) := by
  intro z hz
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact congrArg Subtype.val (hZ.isMulCommutative.is_comm.comm (⟨z, hz⟩ : ↥Z) ⟨x, hx⟩)

end

section

open Subgroup
variable {G : Type} [Group G]

theorem centralizer_pair_le (u y : G) :
    centralizer ({u, y} : Set G) ≤ centralizer ({y} : Set G) :=
  Subgroup.centralizer_le (by simp)

theorem centralizer_pair_le_left' (x y : G) :
    centralizer ({x, y} : Set G) ≤ centralizer ({x} : Set G) :=
  Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (by simp))

theorem e16k_mem_normalizer {x : G} {K : Subgroup G}
    (hKC : K ≤ centralizer ({x} : Set G)) : x ∈ normalizer (K : Set G) :=
  Subgroup.centralizer_le_normalizer (K : Set G)
    (Subgroup.mem_centralizer_iff.2 fun _ hk => Subgroup.mem_centralizer_singleton_iff.1 (hKC hk))

theorem le_centralizer_pair_clB {K : Subgroup G} {x y : G}
    (hx : K ≤ centralizer ({x} : Set G)) (hy : K ≤ centralizer ({y} : Set G)) :
    K ≤ centralizer ({x, y} : Set G) := by
  intro z hz
  rw [Subgroup.mem_centralizer_iff]
  intro w hw
  rcases hw with rfl | hw
  · exact Subgroup.mem_centralizer_iff.mp (hx hz) _ (Set.mem_singleton _)
  · rw [Set.mem_singleton_iff.mp hw]
    exact Subgroup.mem_centralizer_iff.mp (hy hz) _ (Set.mem_singleton _)

theorem sec9n_centralizer_conj_normalizer {A8 : Subgroup G} {n x : G}
    (hn : n ∈ normalizer (A8 : Set G)) :
    x ∈ centralizer (A8 : Set G) ↔ n * x * n⁻¹ ∈ centralizer (A8 : Set G) := by
  have hn' : n⁻¹ ∈ normalizer (A8 : Set G) := (normalizer (A8 : Set G)).inv_mem hn
  have key : ∀ h : G, h ∈ A8 ↔ n * h * n⁻¹ ∈ A8 := Subgroup.mem_normalizer_iff.mp hn
  have key' : ∀ h : G, h ∈ A8 ↔ n⁻¹ * h * n ∈ A8 := by
    intro h
    simpa using Subgroup.mem_normalizer_iff.mp hn' h
  constructor
  · intro hx h hh
    have hx' := (Subgroup.mem_centralizer_iff.mp hx) (n⁻¹ * h * n) ((key' h).mp hh)
    calc h * (n * x * n⁻¹) = n * ((n⁻¹ * h * n) * x) * n⁻¹ := by group
      _ = n * (x * (n⁻¹ * h * n)) * n⁻¹ := by rw [hx']
      _ = (n * x * n⁻¹) * h := by group
  · intro hx h hh
    have hx' := (Subgroup.mem_centralizer_iff.mp hx) (n * h * n⁻¹) ((key h).mp hh)
    have hxh : h * x = x * h := by
      have := congrArg (fun z => n⁻¹ * z * n) hx'
      simpa [mul_assoc] using this
    exact hxh

end

section

open Subgroup
variable {G : Type} [Group G] (Y : Subgroup G)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_ne_top_of_not_mem_center {b : G} (hbZ : b ∉ center G) :
    centralizer ({b} : Set G) ≠ ⊤ := fun htop =>
  hbZ (mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (htop ▸ mem_top g))

omit [Finite G] in
theorem l34gAct_eq_one_iff {V : Subgroup G} {x : G}
    (hx : x ∈ normalizer (V : Set G)) :
    V.normalizerMonoidHom ⟨x, hx⟩ = 1 ↔ ∀ v ∈ V, x * v = v * x := by
  constructor
  · intro h v hv
    have := congrArg (fun φ : MulAut V => ((φ ⟨v, hv⟩ : V) : G)) h
    simp at this
    exact mul_inv_eq_iff_eq_mul.mp this
  · intro h
    ext w
    simp
    exact mul_inv_eq_iff_eq_mul.mpr (h w w.2)

omit [Finite G] in
theorem l5_centralizer_pair (v w : G) :
    Subgroup.centralizer ({v, w} : Set G) =
      Subgroup.centralizer ({v} : Set G) ⊓ Subgroup.centralizer ({w} : Set G) := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

omit [Finite G] in
theorem normalizer_zpowers_le_normalizer_centralizer' (u : G) :
    normalizer ((zpowers u : Subgroup G) : Set G) ≤
      normalizer ((centralizer ({u} : Set G) : Subgroup G) : Set G) := by
  have key : ∀ g ∈ normalizer ((zpowers u : Subgroup G) : Set G), ∀ c ∈ centralizer ({u} : Set G),
      g * c * g⁻¹ ∈ centralizer ({u} : Set G) := by
    intro g hg c hc
    have hgu : g⁻¹ * u * g ∈ zpowers u := (mem_normalizer_iff''.mp hg u).mp (mem_zpowers u)
    obtain ⟨m, hm⟩ := hgu
    have hcu : c * u = u * c := mem_centralizer_singleton_iff.mp hc
    have hcm : c * u ^ m = u ^ m * c := ((Commute.zpow_right (Commute.symm hcu.symm) m) :)
    rw [mem_centralizer_singleton_iff]
    have hum : g⁻¹ * u * g = u ^ m := hm.symm
    calc g * c * g⁻¹ * u = g * c * (g⁻¹ * u * g) * g⁻¹ := by group
      _ = g * (c * u ^ m) * g⁻¹ := by rw [hum]; group
      _ = g * (u ^ m * c) * g⁻¹ := by rw [hcm]
      _ = g * (g⁻¹ * u * g) * c * g⁻¹ := by rw [hum]; group
      _ = u * (g * c * g⁻¹) := by group
  intro g hg
  refine mem_normalizer_iff.mpr fun c => ⟨key g hg c, fun hc => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hc
  simpa [mul_assoc] using this

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {z : G} {h : G}

omit [Finite G] in
lemma s888cn_conj_zpow {n z ζ : G} (hn : n ∈ centralizer ({z} : Set G))
    (hζ : ζ ∈ zpowers z) : n * ζ * n⁻¹ = ζ := by
  obtain ⟨k, hk⟩ := hζ
  rw [← hk]
  have hcz : Commute n z := Subgroup.mem_centralizer_singleton_iff.mp hn
  exact (hcz.zpow_right k).mul_inv_cancel

end

section

open Subgroup
variable {G : Type} [Group G] {L : Subgroup G}

lemma inf_centralizer_subgroupOf_eq_center (L : Subgroup G) :
    (L ⊓ centralizer (L : Set G)).subgroupOf L = center ↥L := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨-, hx⟩ g
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp hx) g g.2)
  · intro hx
    refine ⟨x.2, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
    exact congrArg Subtype.val (hx ⟨g, hg⟩)

end

section

open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
lemma map_conj_map_subtype_eq_map_normalizerMonoidHom (L : Subgroup (MulAut W)) (t : MulAut W)
    (htN : t ∈ Subgroup.normalizer (L : Set (MulAut W))) (Z : Subgroup ↥L) :
    (Z.map L.subtype).map (MulAut.conj t).toMonoidHom =
      (Z.map (L.normalizerMonoidHom ⟨t, htN⟩).toMonoidHom).map L.subtype := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end

section

open Subgroup
variable {X : Type} [Group X]

theorem map_subtype_centralizer_mk {S : Subgroup X} {a : X} (ha : a ∈ S) :
    (centralizer ({(⟨a, ha⟩ : S)} : Set S)).map S.subtype = centralizer ({a} : Set X) ⊓ S := by
  ext z
  simp only [mem_map, mem_centralizer_singleton_iff, mem_inf, Subgroup.coe_subtype]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨congrArg Subtype.val hw, w.2⟩
  · rintro ⟨hz, hzS⟩
    exact ⟨⟨z, hzS⟩, Subtype.ext hz, rfl⟩

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X] {t : X}

end

section

open scoped BigOperators
open scoped commutatorElement
open scoped Pointwise
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- An element centralized by a generator is centralized by its powers. -/
lemma centralizes_zpowers_of_centralized {r a : G}
    (h : r * a * r⁻¹ = a) :
    a ∈ Subgroup.centralizer ((Subgroup.zpowers r : Subgroup G) : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  have hcomm : r * a = a * r := by
    calc
      r * a = (r * a * r⁻¹) * r := by group
      _ = a * r := by rw [h]
  have hr : r ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hcomm
  have hz : Subgroup.zpowers r ≤ Subgroup.centralizer ({a} : Set G) :=
    Subgroup.zpowers_le.mpr hr
  have hsa : s * a = a * s := by
    have hc := hz hs
    rwa [Subgroup.mem_centralizer_singleton_iff] at hc
  exact hsa

end

section

open scoped Bracket
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem normalizes_centralizer_of_comm {S : Subgroup G} {x : G}
    (hx : ∀ s ∈ S, x * s = s * x) :
    x ∈ Subgroup.normalizer ((Subgroup.centralizer (S : Set G) : Subgroup G) : Set G) := by
  have hxi : ∀ s ∈ S, x⁻¹ * s = s * x⁻¹ := by
    intro s hs
    calc x⁻¹ * s = x⁻¹ * (s * x) * x⁻¹ := by group
      _ = x⁻¹ * (x * s) * x⁻¹ := by rw [hx s hs]
      _ = s * x⁻¹ := by group
  rw [Subgroup.mem_normalizer_iff]
  intro c
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  constructor
  · intro hc s hs
    calc s * (x * c * x⁻¹) = (s * x) * c * x⁻¹ := by group
      _ = (x * s) * c * x⁻¹ := by rw [← hx s hs]
      _ = x * (s * c) * x⁻¹ := by group
      _ = x * (c * s) * x⁻¹ := by rw [hc s hs]
      _ = x * c * (s * x⁻¹) := by group
      _ = x * c * (x⁻¹ * s) := by rw [hxi s hs]
      _ = x * c * x⁻¹ * s := by group
  · intro hc s hs
    have hsx : x⁻¹ * s * x = s := by
      rw [mul_assoc, ← hx s hs, ← mul_assoc, inv_mul_cancel, one_mul]
    calc s * c = (x⁻¹ * s * x) * c := by rw [hsx]
      _ = x⁻¹ * (s * (x * c * x⁻¹)) * x := by group
      _ = x⁻¹ * (x * c * x⁻¹ * s) * x := by rw [hc s hs]
      _ = (x⁻¹ * x) * c * (x⁻¹ * s * x) := by group
      _ = c * s := by rw [inv_mul_cancel, one_mul, hsx]

end

section

open scoped Matrix
open Subgroup
variable {G : Type*} [Group G] {Q : Subgroup G}

theorem kgLangS1AUniCompAux_normalizerMonoidHom_coe (n : normalizer (Q : Set G)) (q : Q) :
    ((Q.normalizerMonoidHom n q : Q) : G) = (n : G) * q * (n : G)⁻¹ := by
  simp

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_eq_one_of_fix {e k : G} (h : k * e * k⁻¹ = e) : ⁅e, k⁆ = 1 := by
  have hke : k * e = e * k := by
    calc k * e = k * e * k⁻¹ * k := by group
      _ = e * k := by rw [h]
  rw [commutatorElement_def, ← hke]
  group

end

section

open scoped Pointwise commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem r871shp_inf_centralizer_eq_center_map (P : Subgroup X) :
    P ⊓ Subgroup.centralizer (P : Set X) = (Subgroup.center ↥P).map P.subtype := by
  ext x
  constructor
  · rintro ⟨hxP, hxC⟩
    exact ⟨⟨x, hxP⟩, Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC y y.2), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun z hz =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z, hz⟩)⟩

end

section

open scoped Pointwise commutatorElement IsMulCommutative
variable {G : Type*} [Group G]

lemma commutatorElement_eq_of_div_mem_centralizer
    {H : Subgroup G} {a b h : G}
    (hbN : b ∈ Subgroup.normalizer (H : Set G))
    (hab : a / b ∈ Subgroup.centralizer (H : Set G))
    (hh : h ∈ H) :
    ⁅h, a⁆ = ⁅h, b⁆ := by
  let c : G := a / b
  have ha : a = c * b := by
    simp [c, div_eq_mul_inv, mul_assoc]
  have hcH : c ∈ Subgroup.centralizer (H : Set G) := hab
  have hhc : h * c = c * h :=
    Subgroup.mem_centralizer_iff.mp hcH h hh
  have hcommH : ⁅h, b⁆ ∈ H := by
    have hzb : Subgroup.zpowers b ≤ Subgroup.normalizer (H : Set G) :=
      Subgroup.zpowers_le.mpr hbN
    have hrev : ⁅Subgroup.zpowers b, H⁆ ≤ H :=
      Subgroup.le_normalizer_iff_commutator_le_right.mp hzb
    have hle : ⁅H, Subgroup.zpowers b⁆ ≤ H := by
      simpa [Subgroup.commutator_comm] using hrev
    exact hle (Subgroup.commutator_mem_commutator hh (Subgroup.mem_zpowers b))
  have hkc : ⁅h, b⁆ * c = c * ⁅h, b⁆ :=
    Subgroup.mem_centralizer_iff.mp hcH ⁅h, b⁆ hcommH
  rw [ha]
  simp only [commutatorElement_def, mul_inv_rev]
  calc
    h * (c * b) * h⁻¹ * (b⁻¹ * c⁻¹) =
        (h * c) * b * h⁻¹ * b⁻¹ * c⁻¹ := by group
    _ = (c * h) * b * h⁻¹ * b⁻¹ * c⁻¹ := by rw [hhc]
    _ = c * (h * b * h⁻¹ * b⁻¹) * c⁻¹ := by group
    _ = h * b * h⁻¹ * b⁻¹ := by rw [← commutatorElement_def, ← hkc]; group

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

set_option linter.unusedSectionVars false in
theorem map_centralizer_tri {G' : Type*} [Group G'] (e : G ≃* G') (J : Subgroup G) :
    (centralizer (J : Set G)).map e.toMonoidHom =
      centralizer ((J.map e.toMonoidHom : Subgroup G') : Set G') := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨h, hh, rfl⟩
    rw [← map_mul, ← map_mul, hy h hh]
  · refine ⟨e.symm x, fun h hh => e.injective ?_, e.apply_symm_apply x⟩
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hx (e h) ⟨h, hh, rfl⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_bot : centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_centralizer_iff]
  intro x hx
  rw [SetLike.mem_coe, mem_bot] at hx
  rw [hx, one_mul, mul_one]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem c16_comm_mul_of_abelian {A : Subgroup G} {t : G}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hAt : ∀ f ∈ A, ⁅f, t⁆ ∈ A)
    {a b : G} (ha : a ∈ A) (hb : b ∈ A) : ⁅a * b, t⁆ = ⁅a, t⁆ * ⁅b, t⁆ := by
  have hbA : ⁅b, t⁆ ∈ A := hAt b hb
  have haA : ⁅a, t⁆ ∈ A := hAt a ha
  have hconj : a * ⁅b, t⁆ * a⁻¹ = ⁅b, t⁆ := by
    rw [hA a ha (⁅b, t⁆) hbA, mul_assoc, mul_inv_cancel, mul_one]
  rw [commutatorElement_mul_left_eq_conj_mul, hconj]
  exact (hA (⁅a, t⁆) haA (⁅b, t⁆) hbA).symm

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] {U : Type*} [Group U]

theorem ggRCQL_range_inf_centralizer {ψ : U →* G} (hψ : Function.Injective ψ) (y : U) :
    ψ.range ⊓ centralizer {ψ y} = (centralizer {y}).map ψ := by
  apply le_antisymm
  · rintro _ ⟨⟨B, rfl⟩, hB⟩
    have hB' : ψ B * ψ y = ψ y * ψ B := mem_centralizer_singleton_iff.mp hB
    exact ⟨B, mem_centralizer_singleton_iff.mpr (hψ (by rw [map_mul, map_mul, hB'])), rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    refine mem_inf.mpr ⟨⟨B, rfl⟩, ?_⟩
    have hBc : Commute B y := mem_centralizer_singleton_iff.mp hB
    exact mem_centralizer_singleton_iff.mpr (hBc.map ψ)

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type u} [Group K] [Finite K]

omit [Finite K] in
theorem normal_subgroupOf_of_commutator {A B : Subgroup K} (hBA : B ≤ A)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ B) :
    (B.subgroupOf A).Normal := by
  rw [Subgroup.normal_subgroupOf_iff hBA]
  intro h k hh hk
  have hk' : k * h * k⁻¹ = ⁅k, h⁆ * h := by group
  rw [hk']
  exact B.mul_mem (hcomm k hk h (hBA hh)) hh

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X]

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem cn_conj_mem {M : Subgroup X} {g : X} (hg : ∀ m ∈ M, ⁅m, g⁆ ∈ M) {x : X}
    (hx : x ∈ M) : g * x * g⁻¹ ∈ M := by
  have h1 := M.mul_mem hx (hg x⁻¹ (M.inv_mem hx))
  have h2 : x * ⁅x⁻¹, g⁆ = g * x * g⁻¹ := by
    rw [commutatorElement_def]
    group
  rwa [h2] at h1

end

section

open scoped commutatorElement
open scoped Matrix
variable {G : Type} [Group G] [Finite G] {N₀ : Subgroup G} {N₁ : Subgroup G}

omit [Finite G] in
theorem a5_N₀_le_normalizer_N₁ (hN1le : N₁ ≤ N₀)
    (hcomm : ∀ x ∈ N₀, ∀ y ∈ N₀, ⁅x, y⁆ ∈ N₁) :
    N₀ ≤ Subgroup.normalizer (N₁ : Set G) := by
  rw [Subgroup.le_normalizer_iff_commutator_le_right, Subgroup.commutator_le]
  intro x hx y hy
  exact hcomm x hx y (hN1le hy)

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

lemma fzrAux_comm_conj_mul {x y z : G} (h : x * y = y * x) :
    ⁅x, y * z⁆ = y * ⁅x, z⁆ * y⁻¹ := by
  have h1 : ⁅x, y⁆ = 1 := by rw [commutatorElement_def, h]; group
  rw [commutatorElement_mul_right_eq_mul_conj, h1, one_mul]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mul_left_mul_inv (q x u : G) :
    ⁅q * x, u⁆ * ⁅x, u⁆⁻¹ = ⁅q, x * u * x⁻¹⁆ := by
  simp only [commutatorElement_def]
  group

omit [Finite G] in
lemma conj_eq_scalar_mul {x y z : G} (h : ⁅x, y⁆ = z) : x * y * x⁻¹ = z * y := by
  rw [commutatorElement_def] at h
  calc x * y * x⁻¹ = (x * y * x⁻¹ * y⁻¹) * y := by group
    _ = z * y := by rw [h]

omit [Finite G] in
theorem le_centralizer_of_mem_center_map {P : Subgroup G} {x : G}
    (hx : x ∈ (Subgroup.center P).map P.subtype) : P ≤ Subgroup.centralizer ({x} : Set G) := by
  obtain ⟨z, hz, rfl⟩ := hx
  intro y hy
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)

omit [Finite G] in
theorem pgc_conj_mem_centralizer {U : Subgroup G} {g c : G}
    (hg : g ∈ Subgroup.centralizer (U : Set G)) (hc : c ∈ Subgroup.centralizer (U : Set G)) :
    g * c * g⁻¹ ∈ Subgroup.centralizer (U : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hc hg ⊢
  intro u hu
  have h1 : u * g = g * u := hg u hu
  have h2 : u * c = c * u := hc u hu
  have h3 : u * g⁻¹ = g⁻¹ * u := by
    calc u * g⁻¹ = g⁻¹ * (g * u) * g⁻¹ := by group
      _ = g⁻¹ * (u * g) * g⁻¹ := by rw [h1]
      _ = g⁻¹ * u := by group
  calc u * (g * c * g⁻¹) = (u * g) * c * g⁻¹ := by group
    _ = (g * u) * c * g⁻¹ := by rw [h1]
    _ = g * (u * c) * g⁻¹ := by group
    _ = g * (c * u) * g⁻¹ := by rw [h2]
    _ = g * c * (u * g⁻¹) := by group
    _ = g * c * (g⁻¹ * u) := by rw [h3]
    _ = (g * c * g⁻¹) * u := by group

omit [Finite G] in
theorem sec54D_conj_comm_eq (s x y : G) :
    ⁅s, ⁅x, y⁆⁆ = ⁅⁅s, x⁆ * x, ⁅s, y⁆ * y⁆ * ⁅x, y⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

omit [Finite G] in
theorem y5x_mem_normalizer_centralizer {S : Set G} {b : G} (hb : ∀ s ∈ S, s * b = b * s) :
    b ∈ Subgroup.normalizer (Subgroup.centralizer S : Set G) := by
  have key : ∀ (c : G), (∀ s ∈ S, s * c = c * s) →
      ∀ g ∈ Subgroup.centralizer S, c * g * c⁻¹ ∈ Subgroup.centralizer S := by
    intro c hc g hg s hs
    have hg' : s * g = g * s := Subgroup.mem_centralizer_iff.1 hg s hs
    have hsc : s * c = c * s := hc s hs
    have hsc' : s * c⁻¹ = c⁻¹ * s := by
      calc s * c⁻¹ = c⁻¹ * (c * s) * c⁻¹ := by group
        _ = c⁻¹ * (s * c) * c⁻¹ := by rw [hsc]
        _ = c⁻¹ * s := by group
    calc s * (c * g * c⁻¹) = (s * c) * g * c⁻¹ := by group
      _ = (c * s) * g * c⁻¹ := by rw [hsc]
      _ = c * (s * g) * c⁻¹ := by group
      _ = c * (g * s) * c⁻¹ := by rw [hg']
      _ = (c * g * c⁻¹) * s := by
        calc c * (g * s) * c⁻¹ = c * g * (s * c⁻¹) := by group
          _ = c * g * (c⁻¹ * s) := by rw [hsc']
          _ = c * g * c⁻¹ * s := by group
  have hbi : ∀ s ∈ S, s * b⁻¹ = b⁻¹ * s := by
    intro s hs
    calc s * b⁻¹ = b⁻¹ * (b * s) * b⁻¹ := by group
      _ = b⁻¹ * (s * b) * b⁻¹ := by rw [hb s hs]
      _ = b⁻¹ * s := by group
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact key b hb h hh
  · intro hh
    have h1 := key b⁻¹ hbi _ hh
    have e : b⁻¹ * (b * h * b⁻¹) * b⁻¹⁻¹ = h := by group
    rwa [e] at h1

omit [Finite G] in
theorem y9x_mem_normalizer_cx {d g : G} (hg : g ∈ Subgroup.centralizer ({d} : Set G)) :
    g ∈ Subgroup.normalizer ((Subgroup.centralizer ({d} : Set G) : Subgroup G) : Set G) := by
  have hgd : Commute g d := Subgroup.mem_centralizer_singleton_iff.1 hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hhd : Commute h d := Subgroup.mem_centralizer_singleton_iff.1 hh
    exact Subgroup.mem_centralizer_singleton_iff.2 ((hgd.mul_left hhd).mul_left hgd.inv_left)
  · intro hh
    have hhd : Commute (g * h * g⁻¹) d := Subgroup.mem_centralizer_singleton_iff.1 hh
    have h1 : Commute (g⁻¹ * (g * h * g⁻¹) * g) d := (hgd.inv_left.mul_left hhd).mul_left hgd
    have h2 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rw [h2] at h1
    exact Subgroup.mem_centralizer_singleton_iff.2 h1

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem y10x_normalizer_cent_of_mem {L : Subgroup G} {a : G} (ha : a ∈ L) :
    a ∈ Subgroup.normalizer (Subgroup.centralizer (L : Set G) : Set G) := by
  have key : ∀ b ∈ L, ∀ c ∈ Subgroup.centralizer (L : Set G), b * c * b⁻¹ ∈ Subgroup.centralizer (L : Set G) := by
    intro b hb c hc
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro l hl
    have hm : b⁻¹ * l * b ∈ L := L.mul_mem (L.mul_mem (L.inv_mem hb) hl) hb
    have hmc := hc _ hm
    calc l * (b * c * b⁻¹) = b * ((b⁻¹ * l * b) * c) * b⁻¹ := by group
      _ = b * (c * (b⁻¹ * l * b)) * b⁻¹ := by rw [hmc]
      _ = b * c * b⁻¹ * l := by group
  rw [Subgroup.mem_normalizer_iff]
  intro c
  constructor
  · intro hc
    exact key a ha c hc
  · intro hc
    have := key a⁻¹ (L.inv_mem ha) _ hc
    have e : a⁻¹ * (a * c * a⁻¹) * a⁻¹⁻¹ = c := by group
    rwa [e] at this

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {V : Subgroup G} {Z : Subgroup G}

theorem normal_subgroupOf_of_comm (hZV : Z ≤ V) (hVc : ∀ v ∈ V, ∀ w ∈ V, ⁅v, w⁆ ∈ Z) :
    (Z.subgroupOf V).Normal := ⟨fun z hz v => by
  rw [Subgroup.mem_subgroupOf] at hz ⊢
  have h := hVc v v.2 z (hZV hz)
  have he : ((v * z * v⁻¹ : ↥V) : G) = ⁅(v : G), (z : G)⁆ * z := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
    group
  rw [he]
  exact Z.mul_mem h hz⟩

end

section

open scoped commutatorElement
variable {K : Type*} [Group K]

theorem pow_mul_mul_inv_pow_of_commute {x y : K} (hc : Commute ⁅x, y⁆ x) :
    ∀ n : ℕ, x ^ n * y * (x ^ n)⁻¹ = ⁅x, y⁆ ^ n * y
  | 0 => by simp
  | n + 1 => by
    have ih := pow_mul_mul_inv_pow_of_commute hc n
    have hxy : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
    calc x ^ (n + 1) * y * (x ^ (n + 1))⁻¹ = x * (x ^ n * y * (x ^ n)⁻¹) * x⁻¹ := by
          rw [pow_succ']; group
      _ = x * (⁅x, y⁆ ^ n * y) * x⁻¹ := by rw [ih]
      _ = ⁅x, y⁆ ^ n * (x * y * x⁻¹) := by
          rw [show x * (⁅x, y⁆ ^ n * y) * x⁻¹ = (x * ⁅x, y⁆ ^ n) * y * x⁻¹ by group,
            ((hc.pow_left n).eq).symm]
          group
      _ = ⁅x, y⁆ ^ (n + 1) * y := by rw [hxy, pow_succ, mul_assoc]

end

section

open scoped commutatorElement
variable {Q : Type*} [Group Q]

theorem commutator_mul_left_of_class_two (hcl : ∀ x y z : Q, ⁅⁅x, y⁆, z⁆ = 1)
    (x x' y : Q) : ⁅x * x', y⁆ = ⁅x, y⁆ * ⁅x', y⁆ := by
  have hcomm : x * ⁅x', y⁆ = ⁅x', y⁆ * x :=
    (commutatorElement_eq_one_iff_mul_comm.mp (hcl x' y x)).symm
  calc ⁅x * x', y⁆ = x * ⁅x', y⁆ * x⁻¹ * ⁅x, y⁆ :=
        commutatorElement_mul_left_eq_conj_mul x x' y
    _ = ⁅x', y⁆ * x * x⁻¹ * ⁅x, y⁆ := by rw [hcomm]
    _ = ⁅x', y⁆ * ⁅x, y⁆ := by group
    _ = ⁅x, y⁆ * ⁅x', y⁆ := commutatorElement_eq_one_iff_mul_comm.mp (hcl x' y ⁅x, y⁆)

end

section

open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem w1369_mem_zpowers_two {t x : MulAut V} (ht2 : t ^ 2 = 1) (hx : x ∈ Subgroup.zpowers t) :
    x = 1 ∨ x = t := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h : t ^ n = t ^ (n % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 2]
    rw [zpow_add, zpow_mul]
    have h2 : t ^ (2 : ℤ) = 1 := by exact_mod_cast ht2
    rw [h2, one_zpow, mul_one]
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with hr | hr
  · left
    rw [h, hr]
    simp
  · right
    rw [h, hr]
    simp

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem commutatorElement_inv_right_conj (v a : X) :
    ⁅v, a⁻¹⁆ = a⁻¹ * ⁅v, a⁆⁻¹ * a⁻¹⁻¹ := by
  simp only [commutatorElement_def]
  group

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

theorem commute_commutatorElement_of_mem_center {x a b : Y} (hu : ⁅x, a⁆ ∈ Subgroup.center Y)
    (hv : ⁅x, b⁆ ∈ Subgroup.center Y) : x * ⁅a, b⁆ = ⁅a, b⁆ * x := by
  have hu' : ∀ g : Y, g * ⁅x, a⁆ = ⁅x, a⁆ * g := fun g => Subgroup.mem_center_iff.1 hu g
  have hv' : ∀ g : Y, g * ⁅x, b⁆ = ⁅x, b⁆ * g := fun g => Subgroup.mem_center_iff.1 hv g
  have hxa : x * a * x⁻¹ = ⁅x, a⁆ * a := by rw [commutatorElement_def]; group
  have hxb : x * b * x⁻¹ = ⁅x, b⁆ * b := by rw [commutatorElement_def]; group
  have hxa' : x * a⁻¹ * x⁻¹ = a⁻¹ * ⁅x, a⁆⁻¹ := by
    rw [show x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ by group, hxa, mul_inv_rev]
  have hxb' : x * b⁻¹ * x⁻¹ = b⁻¹ * ⁅x, b⁆⁻¹ := by
    rw [show x * b⁻¹ * x⁻¹ = (x * b * x⁻¹)⁻¹ by group, hxb, mul_inv_rev]
  have key : x * ⁅a, b⁆ * x⁻¹ = ⁅a, b⁆ := by
    set u := ⁅x, a⁆
    set v := ⁅x, b⁆
    have e1 : x * ⁅a, b⁆ * x⁻¹ =
        (x * a * x⁻¹) * (x * b * x⁻¹) * (x * a⁻¹ * x⁻¹) * (x * b⁻¹ * x⁻¹) := by
      rw [commutatorElement_def]; group
    rw [e1, hxa, hxb, hxa', hxb']
    have hu2 : ∀ g : Y, u⁻¹ * g = g * u⁻¹ := fun g => by
      have := hu' g
      calc u⁻¹ * g = u⁻¹ * (g * u) * u⁻¹ := by group
        _ = u⁻¹ * (u * g) * u⁻¹ := by rw [this]
        _ = g * u⁻¹ := by group
    have hv2 : ∀ g : Y, v⁻¹ * g = g * v⁻¹ := fun g => by
      have := hv' g
      calc v⁻¹ * g = v⁻¹ * (g * v) * v⁻¹ := by group
        _ = v⁻¹ * (v * g) * v⁻¹ := by rw [this]
        _ = g * v⁻¹ := by group
    rw [commutatorElement_def]
    calc u * a * (v * b) * (a⁻¹ * u⁻¹) * (b⁻¹ * v⁻¹)
        = u * (a * v * b * a⁻¹) * u⁻¹ * (b⁻¹ * v⁻¹) := by group
      _ = (a * v * b * a⁻¹) * u * u⁻¹ * (b⁻¹ * v⁻¹) := by rw [← hu']
      _ = a * (v * (b * a⁻¹ * b⁻¹)) * v⁻¹ := by group
      _ = a * ((b * a⁻¹ * b⁻¹) * v) * v⁻¹ := by rw [← hv']
      _ = a * b * a⁻¹ * b⁻¹ := by group
  calc x * ⁅a, b⁆ = x * ⁅a, b⁆ * x⁻¹ * x := by group
    _ = ⁅a, b⁆ * x := by rw [key]

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem conj_mem_of_commutator_mem'' {K : Subgroup Γ} {x l : Γ} (hx : x ∈ K)
    (hxl : ⁅x, l⁆ ∈ K) : l * x * l⁻¹ ∈ K := by
  have e : l * x * l⁻¹ = ⁅x, l⁆⁻¹ * x := by
    simp only [commutatorElement_def]
    group
  rw [e]
  exact K.mul_mem (K.inv_mem hxl) hx

end

section

open scoped commutatorElement Matrix
variable {G : Type} [Group G]

theorem commutator_conj_left (g x l : G) :
    ⁅g * x * g⁻¹, l⁆ = g * ⁅x, g⁻¹ * l * g⁆ * g⁻¹ := by
  simp only [commutatorElement_def]
  group

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem seven_eight_core_mod_le_normalizer_centralizer {B Y : Subgroup G}
    (hYB : Y ≤ Subgroup.normalizer (B : Set G)) :
    Y ≤ Subgroup.normalizer (Subgroup.centralizer (B : Set G) : Set G) := by
  intro y hy
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := Subgroup.mem_map.mp hx
    rw [← hcx]
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro b hb
    have hb' : y⁻¹ * b * y ∈ B := by
      simpa using (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.normalizer (B : Set G)).inv_mem (hYB hy)) b).mp hb
    have h1 := hc (y⁻¹ * b * y) hb'
    change b * (y * c * y⁻¹) = (y * c * y⁻¹) * b
    calc b * (y * c * y⁻¹) = y * ((y⁻¹ * b * y) * c) * y⁻¹ := by group
      _ = y * (c * (y⁻¹ * b * y)) * y⁻¹ := by rw [h1]
      _ = (y * c * y⁻¹) * b := by group
  · intro x hx
    refine Subgroup.mem_map.mpr ⟨y⁻¹ * x * y, ?_, ?_⟩
    · rw [Subgroup.mem_centralizer_iff] at hx ⊢
      intro b hb
      have hb' : y * b * y⁻¹ ∈ B :=
        (Subgroup.mem_normalizer_iff.mp (hYB hy) b).mp hb
      have h1 := hx (y * b * y⁻¹) hb'
      calc b * (y⁻¹ * x * y) = y⁻¹ * ((y * b * y⁻¹) * x) * y := by group
        _ = y⁻¹ * (x * (y * b * y⁻¹)) * y := by rw [h1]
        _ = (y⁻¹ * x * y) * b := by group
    · change y * (y⁻¹ * x * y) * y⁻¹ = x
      group

end

section

open scoped commutatorElement Pointwise
variable {X : Type} [Group X] [Finite X]

end

section

open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem w1369_zpowers_mem_of_mem {U : Subgroup W} {t : MulAut W} (ht2 : t * t = 1)
    (ht : ∀ u ∈ U, t u ∈ U) : ∀ x ∈ Subgroup.zpowers t, ∀ u ∈ U, x u ∈ U := by
  intro x hx u hu
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have ht2z : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht2]
  rw [zpow_eq_zpow_emod n ht2z]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [h, zpow_zero]
    simpa using hu
  · rw [h, zpow_one]
    exact ht u hu

end

section

variable {G : Type u} [Group G] [Finite G] {X : Subgroup G}

end

section

variable {G : Type*} [Group G]

theorem s14111_le_normalizer_inf_centralizer {M V : Subgroup G}
    (hV : M ≤ Subgroup.normalizer (V : Set G)) :
    M ≤ Subgroup.normalizer ((M ⊓ Subgroup.centralizer (V : Set G) : Subgroup G) : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (V : Set G), ∀ c ∈ Subgroup.centralizer (V : Set G),
      g * c * g⁻¹ ∈ Subgroup.centralizer (V : Set G) := by
    intro g hg c hc
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro v hv
    have hv' : g⁻¹ * v * g ∈ V := (Subgroup.mem_normalizer_iff''.mp hg v).mp hv
    have h := hc _ hv'
    calc v * (g * c * g⁻¹) = g * ((g⁻¹ * v * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * v * g)) * g⁻¹ := by rw [h]
      _ = g * c * g⁻¹ * v := by group
  intro g hg
  refine Subgroup.inf_normalizer_le_normalizer_inf
    (Subgroup.mem_inf.mpr ⟨Subgroup.le_normalizer hg, ?_⟩)
  rw [Subgroup.mem_normalizer_iff]
  intro c
  refine ⟨fun hc => key g (hV hg) c hc, fun hc => ?_⟩
  simpa [mul_assoc] using key g⁻¹ (inv_mem (hV hg)) _ hc

theorem tt_map_conj_centralizer_le (g x : G) :
    (Subgroup.centralizer ({x} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom ≤
      Subgroup.centralizer ({(MulAut.conj g⁻¹).toMonoidHom x} : Set G) := by
  have h := Subgroup.map_centralizer_le_centralizer_image ({x} : Set G)
    (MulAut.conj g⁻¹).toMonoidHom
  rwa [Set.image_singleton] at h

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem conj_inv_mem_centralizer_of_mem {b z y : G}
    (hy : y ∈ Subgroup.centralizer ({b * z * b⁻¹} : Set G)) :
    b⁻¹ * y * b ∈ Subgroup.centralizer ({z} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hy ⊢
  calc (b⁻¹ * y * b) * z = b⁻¹ * (y * (b * z * b⁻¹)) * b := by group
    _ = b⁻¹ * ((b * z * b⁻¹) * y) * b := by rw [hy]
    _ = z * (b⁻¹ * y * b) := by group

end

section

variable {G : Type} [Group G]

theorem centralizer_singleton_eq_inf_subgroupOf (H : Subgroup G) (t : H) :
    Subgroup.centralizer ({t} : Set H) =
      (H ⊓ Subgroup.centralizer ({(t : G)} : Set G)).subgroupOf H := by
  ext c
  simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    SetLike.coe_mem, true_and, Submonoid.commute_coe_coe]

theorem conj_mem_cent_iff {a c : G} {K : Subgroup G} :
    c ∈ Subgroup.centralizer ((K.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) ↔
      a⁻¹ * c * a ∈ Subgroup.centralizer (K : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h l hl
    have h1 := h ((MulAut.conj a) l) (Subgroup.mem_map_of_mem _ hl)
    rw [MulAut.conj_apply] at h1
    calc l * (a⁻¹ * c * a) = a⁻¹ * ((a * l * a⁻¹) * c) * a := by group
      _ = a⁻¹ * (c * (a * l * a⁻¹)) * a := by rw [h1]
      _ = (a⁻¹ * c * a) * l := by group
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.mp hx
    show (MulAut.conj a) l * c = c * (MulAut.conj a) l
    calc (MulAut.conj a) l * c = a * (l * (a⁻¹ * c * a)) * a⁻¹ := by
          rw [MulAut.conj_apply]; group
      _ = a * ((a⁻¹ * c * a) * l) * a⁻¹ := by rw [h l hl]
      _ = c * (MulAut.conj a) l := by rw [MulAut.conj_apply]; group

theorem le_centralizer_of_map_conj {M N : Subgroup G} (w : G)
    (h : M.map (MulAut.conj w).toMonoidHom ≤
      Subgroup.centralizer (N.map (MulAut.conj w).toMonoidHom : Set G)) :
    M ≤ Subgroup.centralizer (N : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  have hxz := Subgroup.mem_centralizer_iff.mp (h (Subgroup.mem_map_of_mem _ hx)) _
    (Subgroup.mem_map_of_mem _ hz)
  apply (MulAut.conj w).injective
  simpa only [map_mul, MulEquiv.coe_toMonoidHom] using hxz

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem centralizer_subgroupOf' {L S : Subgroup G} (hS : S ≤ L) :
    (Subgroup.centralizer (S : Set G)).subgroupOf L =
      Subgroup.centralizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L) := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h s hs
    exact Subtype.ext (h s hs)
  · intro h s hs
    exact congrArg Subtype.val (h ⟨s, hS hs⟩ hs)

omit [Finite G] in
theorem l94_normalizes_inf {L D : Subgroup G} {g : G}
    (hgL : g ∈ Subgroup.normalizer (L : Set G)) (hgD : g ∈ Subgroup.centralizer (D : Set G)) :
    g ∈ Subgroup.normalizer ((L ⊓ Subgroup.centralizer (D : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hgL ⊢
  have hgD' := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hgD)
  intro h
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hgL h, hgD' h]

omit [Finite G] in
theorem s1_center_zpowers {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (x : X)
    (hZ : Subgroup.center Y = Subgroup.zpowers (e x)) :
    Subgroup.center X = Subgroup.zpowers x := by
  have hcen : (Subgroup.center X).map e.toMonoidHom = Subgroup.center Y :=
    Subgroup.map_center_eq e
  have hz : Subgroup.zpowers (e x) = (Subgroup.zpowers x).map e.toMonoidHom :=
    (MonoidHom.map_zpowers e.toMonoidHom x).symm
  rw [hZ, hz] at hcen
  exact Subgroup.map_injective e.injective hcen

end

section

variable {G : Type} [Group G] [Finite G] {P : Subgroup G}

omit [Finite G] in
theorem ker_normalizerMonoidHom_comp_inclusion {L : Subgroup G}
    (hPN : P ≤ Subgroup.normalizer (L : Set G)) :
    (L.normalizerMonoidHom.comp (Subgroup.inclusion hPN)).ker =
      (P ⊓ Subgroup.centralizer (L : Set G)).subgroupOf P := by
  ext x
  have h1 : (L.normalizerMonoidHom.comp (Subgroup.inclusion hPN)) x = 1 ↔
      (x : G) ∈ Subgroup.centralizer (L : Set G) := by
    have := Subgroup.ext_iff.1 L.normalizerMonoidHom_ker (Subgroup.inclusion hPN x)
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf] at this
    exact this
  rw [MonoidHom.mem_ker, h1, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  exact ⟨fun hc => ⟨x.2, hc⟩, fun hc => hc.2⟩

end

section

variable {G : Type} {H : Type} [Group G] [Group H]

theorem dichotomy_map_of_injective {φ : G →* H} (hφ : Function.Injective φ)
    {P A B : Subgroup G} {c : G}
    (hd : (∀ x ∈ P, x * c = c * x) ∨
      ((∀ x ∈ P, (∀ a ∈ A, x * a = a * x) → x ∈ A) ∧
        ∀ b ∈ B, ∃ x ∈ P ⊓ Subgroup.centralizer (B : Set G), x * c * x⁻¹ = b * c)) :
    (∀ x ∈ P.map φ, x * φ c = φ c * x) ∨
      ((∀ x ∈ P.map φ, (∀ a ∈ A.map φ, x * a = a * x) → x ∈ A.map φ) ∧
        ∀ b ∈ B.map φ, ∃ x ∈ P.map φ ⊓ Subgroup.centralizer ((B.map φ : Subgroup H) : Set H),
          x * φ c * x⁻¹ = b * φ c) := by
  rcases hd with h1 | ⟨h2, h3⟩
  · left
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h1 y hy]
  · right
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ hcomm
      have hyA : y ∈ A := h2 y hy (fun a ha => hφ (by
        have := hcomm (φ a) (Subgroup.mem_map_of_mem φ ha)
        simpa only [map_mul] using this))
      exact Subgroup.mem_map_of_mem φ hyA
    · intro b hb
      obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.mp hb
      obtain ⟨x, ⟨hxP, hxC⟩, hxc⟩ := h3 b' hb'
      refine ⟨φ x, Subgroup.mem_inf.mpr ⟨Subgroup.mem_map_of_mem φ hxP, ?_⟩, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro h hh
        have hh' : h ∈ B.map φ := hh
        obtain ⟨b'', hb'', rfl⟩ := Subgroup.mem_map.mp hh'
        have hc := Subgroup.mem_centralizer_iff.mp hxC b'' hb''
        rw [← map_mul, ← map_mul, hc]
      · have := congrArg φ hxc
        simpa only [map_mul, map_inv] using this

end

section

variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

omit [Finite GroupType] in
theorem normalizer_normalizes_centralizer (actor target : Subgroup GroupType)
    (normalized : actor ≤ Subgroup.normalizer (target : Set GroupType)) :
    actor ≤ Subgroup.normalizer (Subgroup.centralizer (target : Set GroupType) : Set GroupType) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro conjugator conjugator_member element member
  apply Subgroup.mem_centralizer_iff.mpr
  intro targetElement target_member
  have inverse_member := Subgroup.le_normalizer_iff.mp normalized conjugator⁻¹
    (actor.inv_mem conjugator_member) targetElement target_member
  have commute := Subgroup.mem_centralizer_iff.mp member _ inverse_member
  have multiplied := congrArg (fun original : GroupType => conjugator * original * conjugator⁻¹) commute
  simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel_right,
    mul_inv_cancel, mul_one] using multiplied

end

section

variable {K : Type*} [Group K]

theorem conj_apply_eq_iff_mem_centralizer (c k : K) : MulAut.conj c k = k ↔ k ∈ Subgroup.centralizer {c} := by
  rw [Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  exact eq_comm

end

section

variable {M : Type} {G : Type} [Group M] [Group G] (ι : M →* G)

theorem map_cent_single (hι : Function.Injective ι) (x : M) :
    Subgroup.centralizer ({ι x} : Set G) ⊓ ι.range =
      (Subgroup.centralizer ({x} : Set M)).map ι := by
  ext y
  constructor
  · rintro ⟨hy, m, rfl⟩
    refine ⟨m, Subgroup.mem_centralizer_iff.2 fun h hh => ?_, rfl⟩
    rw [Set.mem_singleton_iff.1 hh]
    exact hι (by simpa only [map_mul] using
      Subgroup.mem_centralizer_iff.1 hy (ι x) (Set.mem_singleton _))
  · rintro ⟨m, hm, rfl⟩
    refine ⟨Subgroup.mem_centralizer_iff.2 fun h hh => ?_, m, rfl⟩
    rw [Set.mem_singleton_iff.1 hh]
    simpa only [map_mul] using
      congrArg ι (Subgroup.mem_centralizer_iff.1 hm x (Set.mem_singleton _))

end

section

variable {W : Type} [CommGroup W] [Finite W] [Finite (MulAut W)]

omit [Finite W] [Finite (MulAut W)] in
theorem fixed_zpowers {a : MulAut W} {w : W} (h : a w = w) :
    ∀ g ∈ Subgroup.zpowers a, g w = w := by
  have hle : Subgroup.zpowers a ≤ MulAction.stabilizer (MulAut W) w :=
    (Subgroup.zpowers_le).2 (by rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]; exact h)
  intro g hg
  have := hle hg
  rwa [MulAction.mem_stabilizer_iff, MulAut.smul_def] at this

end

section

variable {Y : Type*} [Group Y]

theorem normalizerMonoidHom_pow_apply_coe {X : Subgroup Y} {t : Y}
    (htX : t ∈ Subgroup.normalizer (X : Set Y)) (k : ℕ) (x : X) :
    (((X.normalizerMonoidHom ⟨t, htX⟩ ^ k) x : X) : Y) = t ^ k * x * (t ^ k)⁻¹ := by
  rw [← map_pow]
  rfl

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6

public theorem commutator_sup_center_eq {G : Type*} [Group G] {Z X : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) [Z.Normal] : ⁅X ⊔ Z, X ⊔ Z⁆ = ⁅X, X⁆ := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
    obtain ⟨y, hy, z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hb
    rw [StandardType.TwoLocalAt.commutatorElement_mul_center_left (hZ hz),
      StandardType.TwoLocalAt.commutatorElement_mul_center_right (hZ hz')]
    exact Subgroup.commutator_mem_commutator hx hy
  · exact Subgroup.commutator_mono le_sup_left le_sup_left

end CFSG.LocalAnalysis.WeakClosure81.Asch6

namespace CFSG.RankThree.PartTwo.Sec4.Res417Five.G23

public theorem comm_zpowers_of_le_centralizer {G : Type} [Group G] {E : Subgroup G} {x : G}
    (h : E ≤ Subgroup.centralizer {x}) : ∀ a ∈ E, ∀ b ∈ Subgroup.zpowers x, a * b = b * a := by
  intro a ha b hb
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact (Commute.zpow_right (comm_of_le_centralizer_singleton h a ha) k).eq

end CFSG.RankThree.PartTwo.Sec4.Res417Five.G23

namespace CFSG.StandardType
open CFSG
open scoped commutatorElement

public theorem l02qt1_exists_quotientCentralEquiv
    {J J₀ : Type*} [Group J] [Group J₀]
    (ψ : J →* J₀) (hψ : Function.Surjective ψ)
    (hker : ψ.ker ≤ Subgroup.center J) (hperf : commutator J = ⊤) :
    ∃ e : J ⧸ Subgroup.center J ≃* J₀ ⧸ Subgroup.center J₀,
      ∀ x : J, e (QuotientGroup.mk x) = QuotientGroup.mk (ψ x) := by
  have hle : Subgroup.center J ≤
      ((QuotientGroup.mk' (Subgroup.center J₀)).comp ψ).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    change (ψ x : J₀ ⧸ Subgroup.center J₀) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.map_center_le_center (f := ψ) hψ (Subgroup.mem_map_of_mem ψ hx)
  let F : J ⧸ Subgroup.center J →* J₀ ⧸ Subgroup.center J₀ :=
    QuotientGroup.lift (Subgroup.center J)
      ((QuotientGroup.mk' (Subgroup.center J₀)).comp ψ) hle
  have hFmk : ∀ x : J, F (QuotientGroup.mk x) = QuotientGroup.mk (ψ x) := by
    intro x
    rw [QuotientGroup.lift_mk]
    rfl
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨y', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center J₀) y
    obtain ⟨x, rfl⟩ := hψ y'
    exact ⟨QuotientGroup.mk x, hFmk x⟩
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      intro hx
      rw [hFmk x] at hx
      rw [QuotientGroup.eq_one_iff] at hx
      rw [QuotientGroup.eq_one_iff]
      rw [Subgroup.mem_center_iff]
      intro y
      have hmem : ∀ z : J, ⁅x, z⁆ ∈ Subgroup.center J := by
        intro z
        apply hker
        rw [MonoidHom.mem_ker, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.mp hx (ψ z)).symm
      let f : J →* Subgroup.center J :=
        { toFun := fun z => ⟨⁅x, z⁆, hmem z⟩
          map_one' := by
            apply Subtype.ext
            simp [commutatorElement_one_right]
          map_mul' := fun z w => by
            apply Subtype.ext
            simp only [Subgroup.coe_mul]
            exact l02qt1_commutatorElement_mul_right_center (hmem z) (hmem w) }
      have hfcomm : commutator J ≤ f.ker :=
        Subgroup.commutator_le.2 fun a _ b _ => by
          rw [MonoidHom.mem_ker, map_commutatorElement,
            commutatorElement_eq_one_iff_mul_comm]
          apply Subtype.ext
          simpa using (Subgroup.mem_center_iff.mp (f a).2 (f b)).symm
      have hftriv : f.ker = ⊤ := le_antisymm le_top (hperf ▸ hfcomm)
      have hf1 : f y = 1 := MonoidHom.mem_ker.mp (by rw [hftriv]; trivial)
      have hy1 : ⁅x, y⁆ = 1 := by
        have h := congrArg (fun t : Subgroup.center J => (t : J)) hf1
        simpa [f] using h
      exact (commutatorElement_eq_one_iff_mul_comm (g₁ := y) (g₂ := x)).mp (by
        have h := congrArg Inv.inv hy1
        rwa [commutatorElement_inv, inv_one] at h)
  have hFbij : Function.Bijective F := ⟨hFinj, hFsurj⟩
  refine ⟨MulEquiv.ofBijective F hFbij, ?_⟩
  intro x
  rw [MulEquiv.ofBijective_apply]
  exact hFmk x

end CFSG.StandardType

namespace CFSG.StandardType.FrameRoute.FS81

public theorem commutator_sup_zpowers_le_of_centralizer {G : Type} [Group G] {x : G} {L : Subgroup G}
    (hL : L ≤ Subgroup.centralizer ({x} : Set G)) :
    ⁅Subgroup.zpowers x ⊔ L, Subgroup.zpowers x ⊔ L⁆ ≤ L := by
  let K : Subgroup G := Subgroup.zpowers x ⊔ L
  have hzpN : Subgroup.zpowers x ≤ Subgroup.normalizer (L : Set G) :=
    zpowers_le_normalizer_of_le hL
  have hNnormal : (L.subgroupOf K).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer (H := Subgroup.zpowers x) (N := L) hzpN
  have htop : L.subgroupOf K ⊔ (Subgroup.zpowers x).subgroupOf K = ⊤ := by
    rw [← Subgroup.subgroupOf_sup (A := L) (A' := Subgroup.zpowers x) (B := K)
      le_sup_right le_sup_left, sup_comm, Subgroup.subgroupOf_self]
  have : IsMulCommutative ((Subgroup.zpowers x).subgroupOf K) := inferInstance
  have hcomm : _root_.commutator ↥K ≤ L.subgroupOf K :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (N := L.subgroupOf K)
      (H := (Subgroup.zpowers x).subgroupOf K) htop
  calc ⁅K, K⁆ = (_root_.commutator ↥K).map K.subtype :=
        (Subgroup.map_subtype_commutator K).symm
    _ ≤ (L.subgroupOf K).map K.subtype := Subgroup.map_mono hcomm
    _ = L := by
        rw [Subgroup.subgroupOf_map_subtype, inf_eq_left]
        exact le_sup_right

end CFSG.StandardType.FrameRoute.FS81

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_mem_normalizer {M : Subgroup X} {j : X} (h : ∀ m ∈ M, ⁅m, j⁆ ∈ M)
    (h' : ∀ m ∈ M, ⁅m, j⁻¹⁆ ∈ M) : j ∈ normalizer (M : Set X) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨cn_conj_mem h, fun hx => ?_⟩
  have := cn_conj_mem h' hx
  rwa [show j⁻¹ * (j * x * j⁻¹) * j⁻¹⁻¹ = x by group] at this

end CFSG.OddStandard.Solomon75

namespace CFSG.RankThree.Classical
open scoped commutatorElement Matrix
variable {Y : Type*} [Group Y]

public theorem commutatorElement_pow_right_of_mem_center {z x : Y} (h : ⁅z, x⁆ ∈ Subgroup.center Y)
    (n : ℕ) : ⁅z, x ^ n⁆ = ⁅z, x⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, commutatorElement_mul_right_of_mem_center h, ih, pow_succ]

end CFSG.RankThree.Classical

namespace CFSG.LargeExtraspecial.AS35W
open Subgroup

end CFSG.LargeExtraspecial.AS35W

namespace CFSG.StandardType.TableCRes
open scoped commutatorElement

public theorem tcPerfect_le_of_map_le {U X : Type*} [Group U] [Group X] (ψ : U →* X)
    (hψ : ψ.ker ≤ Subgroup.center U) {A B : Subgroup U} (hA : ⁅A, A⁆ = A)
    (h : A.map ψ ≤ B.map ψ) : A ≤ B := by
  have hdec : ∀ a ∈ A, ∃ b ∈ B, ∃ z ∈ Subgroup.center U, a = b * z := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp (h (Subgroup.mem_map_of_mem ψ ha))
    have hk : b⁻¹ * a ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hba, inv_mul_cancel]
    exact ⟨b, hb, b⁻¹ * a, hψ hk, (mul_inv_cancel_left b a).symm⟩
  have hcomm : ∀ a ∈ A, ∀ a' ∈ A, ⁅a, a'⁆ ∈ B := by
    intro a ha a' ha'
    obtain ⟨b, hb, z, hz, rfl⟩ := hdec a ha
    obtain ⟨b', hb', z', hz', rfl⟩ := hdec a' ha'
    rw [CFSG.commutatorElement_mul_center hz hz', commutatorElement_def]
    exact B.mul_mem (B.mul_mem (B.mul_mem hb hb') (B.inv_mem hb)) (B.inv_mem hb')
  calc A = ⁅A, A⁆ := hA.symm
    _ ≤ B := Subgroup.commutator_le.mpr fun a ha a' ha' => hcomm a ha a' ha'

end CFSG.StandardType.TableCRes

namespace CFSG.HardMathSupport.Dickson.I271

public theorem exists_centralizerEquiv {G : Type} [Group G] {x z : G} (h : IsConj x z) :
    Nonempty (↥(Subgroup.centralizer ({x} : Set G)) ≃* ↥(Subgroup.centralizer ({z} : Set G))) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hmap := lmap_centralizer (MulAut.conj c) x
  rw [MulAut.conj_apply, hc] at hmap
  exact ⟨((Subgroup.centralizer ({x} : Set G)).equivMapOfInjective (MulAut.conj c).toMonoidHom
    (MulAut.conj c).injective).trans (MulEquiv.subgroupCongr hmap)⟩

end CFSG.HardMathSupport.Dickson.I271

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem centralizer_sup_eq_top_of_mulEquiv {X Z : Type} [Group X] [Group Z]
    (e : X ≃* Z) {u v : X}
    (h : Subgroup.centralizer ({e u} : Set Z) ⊔ Subgroup.centralizer ({e v} : Set Z) = ⊤) :
    Subgroup.centralizer ({u} : Set X) ⊔ Subgroup.centralizer ({v} : Set X) = ⊤ := by
  have hmap := congrArg (Subgroup.map e.symm.toMonoidHom) h
  rw [Subgroup.map_sup, Subgroup.map_top_of_surjective _ e.symm.surjective,
    map_centralizer_singleton_eq, map_centralizer_singleton_eq] at hmap
  simpa using hmap

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma43Rest.b6_centralizer_ne_top {G : Type} [Group G]
    (hG : IsSimpleGroup G) (hnonab : ∃ a b : G, a * b ≠ b * a) {X : Subgroup G}
    (hX : X ≠ ⊥) : Subgroup.centralizer (X : Set G) ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := hnonab
  intro htop
  have hsub : X ≤ Subgroup.center G := (Subgroup.centralizer_eq_top_iff_subset).mp htop
  have hcenter : Subgroup.center G = ⊥ := by
    rcases hG.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · exact h
    · exact absurd (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a) hab
  exact hX (eq_bot_iff.mpr (by simpa [hcenter] using hsub))

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

namespace CFSG.ClassicalInvolution.Q3.TL4.E3C269G
open CFSG
variable {G : Type*} {P : Type*} [Group G] [Group P]

public theorem sup_centralizer_eq_top_of_equiv (e : G ≃* P) {t s : G}
    (h : Subgroup.centralizer ({e t} : Set P) ⊔ Subgroup.centralizer ({e s} : Set P) = ⊤) :
    Subgroup.centralizer ({t} : Set G) ⊔ Subgroup.centralizer ({s} : Set G) = ⊤ := by
  rw [← map_centralizer_singleton_eq, ← map_centralizer_singleton_eq, ← Subgroup.map_sup] at h
  rw [eq_top_iff]
  intro y _
  have hy : e y ∈ (Subgroup.centralizer ({t} : Set G) ⊔
      Subgroup.centralizer ({s} : Set G)).map e.toMonoidHom := by
    rw [h]
    exact Subgroup.mem_top _
  obtain ⟨z, hz, hzy⟩ := hy
  rw [← e.injective hzy]
  exact hz

end CFSG.ClassicalInvolution.Q3.TL4.E3C269G

namespace CFSG.Quasithin.Vol2.Ch11.OE1
open Subgroup
variable {G : Type} [Group G] {X : Subgroup G} {m : G}

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.gnYComponent_conj_of_mem_aux1 (hm : m ∈ normalizer (X : Set G)) :
    (centralizer (X : Set G)).map (MulAut.conj m).toMonoidHom = centralizer (X : Set G) :=
  mem_normalizer_iff_map_conj_eq.mp (normalizer_le_normalizer_CE X hm)

end CFSG.Quasithin.Vol2.Ch11.OE1

namespace CFSG.LargeExtraspecial.S5

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.seven_eight_core_frame_exists_sq_eq_of_odd {X : Type*} [Monoid X] {u : X} (hu : Odd (orderOf u)) :
    ∃ k : ℕ, (u ^ k) ^ 2 = u := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k + 1, ?_⟩
  rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ, ← hk,
    pow_orderOf_eq_one, one_mul]

end CFSG.LargeExtraspecial.S5

namespace CFSG.StandardType.E6QTwo
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {K : Type} [Field K] [Finite K] {Bs : Subgroup G} {L : Subgroup G}

omit [Finite G] in
public theorem e6QTwoNNormalizesCenter
    {Bs L : Subgroup G}
    (hNL : Bs ≤ Subgroup.normalizer (L : Set G)) :
    Bs ≤ Subgroup.normalizer ((L ⊓ Subgroup.centralizer (L : Set G)) : Set G) := by
  have hC : Bs ≤ Subgroup.normalizer (Subgroup.centralizer (L : Set G) : Set G) :=
    hNL.trans (normalizer_le_centralizer_normalizer L)
  exact (le_inf hNL hC).trans
    (Subgroup.inf_normalizer_le_normalizer_inf (H := L)
      (K := Subgroup.centralizer (L : Set G)))

end CFSG.StandardType.E6QTwo

namespace CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {Ω : Type*} [Group Ω]

public theorem i224_comm_mem_centralizer_right {A : Subgroup Ω} {g h : Ω}
    (hg : g ∈ Subgroup.normalizer (A : Set Ω)) (hh : h ∈ Subgroup.centralizer (A : Set Ω)) :
    g * h * g⁻¹ * h⁻¹ ∈ Subgroup.centralizer (A : Set Ω) :=
  (Subgroup.centralizer (A : Set Ω)).mul_mem (conj_mem_centralizer_of_mem_normalizer hg hh)
    ((Subgroup.centralizer (A : Set Ω)).inv_mem hh)

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.ComponentClassification.HarrisLit.HarrisEnd
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_conj_inf_centralizer' (a b c : G) :
    (centralizer ({a} : Set G) ⊓ centralizer {b}).map (MulAut.conj c).toMonoidHom =
      centralizer ({c * a * c⁻¹} : Set G) ⊓ centralizer {c * b * c⁻¹} := by
  rw [Subgroup.map_inf_eq _ _ _ (MulAut.conj c).injective, map_conj_cen,
    map_conj_cen]

end CFSG.ComponentClassification.HarrisLit.HarrisEnd

namespace CFSG.RankThree.GroupTheory.SteinbergBY
open Subgroup
open scoped commutatorElement
variable {P : Type*} [Group P]

public theorem map_center_le (D : Subgroup P) : (center D).map D.subtype ≤ D := by
  rw [center_map_subtype_eq_inf_centralizer]
  exact inf_le_left

end CFSG.RankThree.GroupTheory.SteinbergBY

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

public theorem commutator_sup_center_le {G : Type*} [Group G] {A Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) : ⁅A ⊔ Z, A ⊔ Z⁆ ≤ A := by
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a, ha, c, hc, rfl⟩ := (Subgroup.mem_sup_of_normal_right).mp hx
  obtain ⟨b, hb, d, hd, rfl⟩ := (Subgroup.mem_sup_of_normal_right).mp hy
  rw [comm_mul_central a b (hZ hc) (hZ hd)]
  simpa only [commutatorElement_def] using
    A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha)) (A.inv_mem hb)

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.ClassicalInvolution.ModelFacts.OddCover
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem comm_mul_central_left {z a b : E} (hz : z ∈ Subgroup.center E) : ⁅a, z * b⁆ = ⁅a, b⁆ := by
  rw [← commutatorElement_inv, comm_central_mul_left hz, commutatorElement_inv]

end CFSG.ClassicalInvolution.ModelFacts.OddCover

namespace CFSG.ComponentClassification.HarrisLit.L35
open CFSG
open Subgroup
open scoped commutatorElement Pointwise

public theorem commutator_sup_center_le {Y : Type} [Group Y] (H : Subgroup Y) :
    ⁅H ⊔ center Y, H ⊔ center Y⁆ ≤ ⁅H, H⁆ := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hset := Subgroup.mul_normal H (center Y)
  have ha' : a ∈ (H : Set Y) * (center Y : Set Y) := hset ▸ ha
  have hb' : b ∈ (H : Set Y) * (center Y : Set Y) := hset ▸ hb
  obtain ⟨x, hx, c, hc, rfl⟩ := ha'
  obtain ⟨y, hy, d, hd, rfl⟩ := hb'
  have hxc : x * c = c * x := (mem_center_iff.mp hc x)
  have hyd : y * d = d * y := (mem_center_iff.mp hd y)
  show ⁅x * c, y * d⁆ ∈ ⁅H, H⁆
  rw [hxc, hyd, commutatorElement_center_mul hc hd]
  exact commutator_mem_commutator hx hy

end CFSG.ComponentClassification.HarrisLit.L35

namespace CFSG.RankThree.PartTwo.Sec11.Final1128Proof.Core
open scoped commutatorElement
variable {G : Type*} [Group G] {P : Subgroup G}

public theorem _root_.CFSG.ComponentClassification.GSThmB.conj_mem_commutator_of_mem_normalizer {n z : G} (hn : n ∈ Subgroup.normalizer (P : Set G))
    (hz : z ∈ ⁅P, P⁆) : n * z * n⁻¹ ∈ ⁅P, P⁆ := by
  have hP : P.map (MulAut.conj n).toMonoidHom = P := Subgroup.mem_normalizer_iff_map_conj_eq.mp hn
  have hmap : (⁅P, P⁆ : Subgroup G).map (MulAut.conj n).toMonoidHom = ⁅P, P⁆ := by
    rw [Subgroup.map_commutator, hP]
  rw [← hmap]
  exact ⟨z, hz, by simp [MulAut.conj_apply]⟩

end CFSG.RankThree.PartTwo.Sec11.Final1128Proof.Core

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
variable {Y : Type*} [Group Y]

public theorem eq_one_or_eq_of_mem_zpowers [Finite Y] {s y : Y} (hs : orderOf s = 2)
    (hy : y ∈ zpowers s) : y = 1 ∨ y = s := by
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hy)
  rw [← pow_mod_orderOf, hs]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  · exact Or.inl (pow_zero s)
  · exact Or.inr (pow_one s)

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.BrauerLinearThree
variable {G : Type} [Group G] {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem mem_centralizer_zpowers_iff {g x : G} :
    x ∈ Subgroup.centralizer (Subgroup.zpowers g : Set G) ↔ g * x = x * g := by
  rw [centralizer_zpowers', Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end CFSG.BrauerLinearThree

namespace CFSG.LieType.Multipliers.L34Upper
open Subgroup
open CFSG.LieType.Multipliers
open scoped commutatorElement
variable {G : Type*} {E : Type*} {S : Type*} [Group G] [Group E] [Group S]

public theorem eq_of_mem_commutator (q : E →* S) (hker : q.ker ≤ center E) (φ φ' : G →* E)
    (h : q.comp φ = q.comp φ') {x : G} (hx : x ∈ commutator G) : φ x = φ' x := by
  have hc : ∀ y, (φ y)⁻¹ * φ' y ∈ center E := fun y => hker <| by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, h, MonoidHom.comp_apply,
      inv_mul_cancel]
  have hle : commutator G ≤ MonoidHom.eqLocus φ φ' := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    change φ ⁅a, b⁆ = φ' ⁅a, b⁆
    rw [map_commutatorElement, map_commutatorElement]
    have ha : φ' a = φ a * ((φ a)⁻¹ * φ' a) := by group
    have hb : φ' b = φ b * ((φ b)⁻¹ * φ' b) := by group
    rw [ha, hb, comm_mul_central _ _ (hc a) (hc b)]
  exact hle hx

end CFSG.LieType.Multipliers.L34Upper

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm2.IVK812.map_conj_le_centralizer {K : Subgroup G} {a : G} (d : G)
    (hK : K ≤ Subgroup.centralizer ({a} : Set G)) :
    K.map (MulAut.conj d).toMonoidHom ≤ Subgroup.centralizer ({d * a * d⁻¹} : Set G) := by
  rw [← map_conj_cen]
  exact Subgroup.map_mono hK

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance

namespace CFSG.Quasithin.S153D
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem mem_of_sq_mem {N : Subgroup Q} {x : Q} (h3 : x ^ 3 = 1) (h : x * x ∈ N) : x ∈ N := by
  have h4 : (x * x) * (x * x) = x ^ 3 * x := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have : x = (x * x) * (x * x) := by
    rw [h4, h3, one_mul]
  rw [this]
  exact N.mul_mem h h

end CFSG.Quasithin.S153D
