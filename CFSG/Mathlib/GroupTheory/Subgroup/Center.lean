module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Order.CompletePartialOrder
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Topology.Defs.Basic

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Subgroup.Center`

Lemmas about notions from `Mathlib.GroupTheory.Subgroup.Center` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe groupUniverse u

namespace CFSG

theorem A2_commutator_mul_central {Y : Type*} [Group Y] (s t z w : Y) (hz : z ∈ Subgroup.center Y) (hw : w ∈ Subgroup.center Y) :
    s * z * (t * w) * (s * z)⁻¹ * (t * w)⁻¹ = s * t * s⁻¹ * t⁻¹ := by
  have h1 := Subgroup.mem_center_iff.1 hz
  have h2 := Subgroup.mem_center_iff.1 hw
  have e1 : s * z * (t * w) * (s * z)⁻¹ * (t * w)⁻¹ = s * (z * (t * w) * z⁻¹) * s⁻¹ * (w⁻¹ * t⁻¹) := by group
  have e2 : z * (t * w) * z⁻¹ = t * w := by
    rw [← h1 (t * w)]; group
  have e3 : w⁻¹ * t⁻¹ = t⁻¹ * w⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, h2 t]
  rw [e1, e2, e3]
  have e4 : s * (t * w) * s⁻¹ * (t⁻¹ * w⁻¹) = s * t * (w * (s⁻¹ * t⁻¹) * w⁻¹) := by group
  rw [e4, ← h2 (s⁻¹ * t⁻¹)]
  group

theorem apply_eq_of_commute_conj {K : Type} [Group K] (hZ : Subgroup.center K = ⊥) {α : MulAut K}
    {s : K} (h : α * MulAut.conj s = MulAut.conj s * α) : α s = s := by
  have key : ∀ z : K, α s * z * (α s)⁻¹ = s * z * s⁻¹ := by
    intro z
    obtain ⟨y, rfl⟩ := α.surjective z
    have := congrArg (fun β : MulAut K => β y) h
    simpa [MulAut.conj_apply, map_mul, map_inv] using this
  have hc : s⁻¹ * α s ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro z
    have h1 : (s⁻¹ * α s) * z * (s⁻¹ * α s)⁻¹ = z := by
      calc (s⁻¹ * α s) * z * (s⁻¹ * α s)⁻¹ = s⁻¹ * (α s * z * (α s)⁻¹) * s := by group
        _ = s⁻¹ * (s * z * s⁻¹) * s := by rw [key z]
        _ = z := by group
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  rw [hZ, Subgroup.mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

open scoped commutatorElement in
open Subgroup in
theorem apply_eq_of_conj_comm {G : Type*} [Group G] (hZ : center G = ⊥) {σ : MulAut G} {t : G}
    (h : MulAut.conj t * σ = σ * MulAut.conj t) : σ t = t := by
  have h1 : MulAut.conj (σ t) = MulAut.conj t := by
    ext y
    have := congrArg (fun χ : MulAut G => χ (σ.symm y)) h
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulEquiv.apply_symm_apply] at this
    rw [MulAut.conj_apply, MulAut.conj_apply, this, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply]
  have h2 : (σ t)⁻¹ * t ∈ center G := by
    rw [mem_center_iff]
    intro y
    have := congrArg (fun χ : MulAut G => χ y) h1
    simp only [MulAut.conj_apply] at this
    calc y * ((σ t)⁻¹ * t) = (σ t)⁻¹ * (σ t * y * (σ t)⁻¹) * t := by group
      _ = (σ t)⁻¹ * (t * y * t⁻¹) * t := by rw [this]
      _ = (σ t)⁻¹ * t * y := by group
  rw [hZ, mem_bot, inv_mul_eq_one] at h2
  exact h2

theorem center_conj_eq {K : Type*} [Group K] {z : K} (hz : z ∈ Subgroup.center K) (u : K) :
    z * u * z⁻¹ = u := by
  rw [← Subgroup.mem_center_iff.mp hz u, mul_inv_cancel_right]

theorem center_eq_bot_of_conj_injective {G : Type*} [Group G]
    (h : Function.Injective (MulAut.conj : G →* MulAut G)) : Subgroup.center G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => h ?_
  rw [map_one]
  ext g
  have := Subgroup.mem_center_iff.1 hz g
  simp only [MulAut.conj_apply, MulAut.one_apply]
  rw [← this]
  group

theorem center_invariant {K : Type} [Group K] (e : MulAut K) (k : K)
    (hk : k ∈ Subgroup.center K) : e k ∈ Subgroup.center K := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨g', rfl⟩ := e.surjective g
  have hk' : ∀ y : K, y * k = k * y := fun y => Subgroup.mem_center_iff.mp hk y
  have := congrArg e (hk' g')
  simp only [map_mul] at this
  exact this

theorem center_map_mulEquiv {A B : Type*} [Group A] [Group B] (χ : A ≃* B) :
    (Subgroup.center A).map χ.toMonoidHom = Subgroup.center B :=
  Subgroup.map_center_eq χ

theorem center_map_mulEquiv_k324 {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    (Subgroup.center X).map (e : X →* Y) = Subgroup.center Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hx
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    change e w * e x = e x * e w
    rw [← map_mul, ← map_mul, hx w]
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [Subgroup.mem_center_iff] at hy
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro z
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hy (e z)

theorem center_map_normal {G : Type*} [Group G] {L : Subgroup G} (hK : L.Normal) :
    ((Subgroup.center ↥L).map L.subtype).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hn
  have hgL : g * (w : G) * g⁻¹ ∈ L := hK.conj_mem _ w.2 g
  refine Subgroup.mem_map.mpr ⟨⟨g * (w : G) * g⁻¹, hgL⟩, ?_, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro l
  apply Subtype.ext
  have hl' : g⁻¹ * (l : G) * g ∈ L := by simpa using hK.conj_mem _ l.2 g⁻¹
  have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hw ⟨g⁻¹ * (l : G) * g, hl'⟩)
  simp only [Subgroup.coe_mul] at hc ⊢
  calc (l : G) * (g * (w : G) * g⁻¹) = g * ((g⁻¹ * (l : G) * g) * (w : G)) * g⁻¹ := by group
    _ = g * ((w : G) * (g⁻¹ * (l : G) * g)) * g⁻¹ := by rw [hc]
    _ = g * (w : G) * g⁻¹ * (l : G) := by group

theorem center_ne_bot_of_mulEquiv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q)
    (h : Subgroup.center P ≠ ⊥) : Subgroup.center Q ≠ ⊥ := by
  intro hQ
  apply h
  rw [eq_bot_iff]
  intro z hz
  have hz' : e z ∈ Subgroup.center Q := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro y
    have h1 := hz (e.symm y)
    calc y * e z = e (e.symm y * z) := by rw [map_mul, MulEquiv.apply_symm_apply]
      _ = e (z * e.symm y) := by rw [h1]
      _ = e z * y := by rw [map_mul, MulEquiv.apply_symm_apply]
  rw [hQ, Subgroup.mem_bot] at hz'
  rw [Subgroup.mem_bot]
  exact e.injective (hz'.trans (map_one e).symm)

theorem center_perm_five : Subgroup.center (Equiv.Perm (Fin 5)) = ⊥ := by
  have key : ∀ g : Equiv.Perm (Fin 5), g * Equiv.swap 0 1 = Equiv.swap 0 1 * g →
      g * (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) =
        (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) * g → g = 1 := by
    decide +kernel
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  exact key g (hg _).symm (hg _).symm

theorem center_trivial_of_center_eq_bot {Y : Type} [Group Y] (h : Subgroup.center Y = ⊥) :
    ∀ y : Y, (∀ y' : Y, y * y' = y' * y) → y = 1 := by
  intro y hy
  have : y ∈ Subgroup.center Y := Subgroup.mem_center_iff.mpr fun g => (hy g).symm
  rw [h] at this
  exact Subgroup.mem_bot.mp this

theorem center_trivial_of_eq_bot {Q : Type*} [Group Q] (h : Subgroup.center Q = ⊥) (z : Q)
    (hz : ∀ y, z * y = y * z) : z = 1 := by
  have : z ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun y => (hz y).symm
  rwa [h, Subgroup.mem_bot] at this

theorem central_conj_eq {K : Type} [Group K] {x : K} (hx : x ∈ Subgroup.center K) (y : K) :
    x * y * x⁻¹ = y := by
  rw [(Subgroup.mem_center_iff.mp hx y).symm, mul_inv_cancel_right]

theorem comm_central_left {H : Type*} [Group H] {c : H} (hc : c ∈ Subgroup.center H) (x y : H) :
    (c * x) * y * (c * x)⁻¹ * y⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  have h := Subgroup.mem_center_iff.1 hc
  calc (c * x) * y * (c * x)⁻¹ * y⁻¹ = (c * (x * y * x⁻¹)) * c⁻¹ * y⁻¹ := by group
    _ = ((x * y * x⁻¹) * c) * c⁻¹ * y⁻¹ := by rw [← h (x * y * x⁻¹)]
    _ = x * y * x⁻¹ * y⁻¹ := by group

theorem comm_central_right {H : Type*} [Group H] {c : H} (hc : c ∈ Subgroup.center H) (x y : H) :
    x * (c * y) * x⁻¹ * (c * y)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  have h := Subgroup.mem_center_iff.1 hc
  calc x * (c * y) * x⁻¹ * (c * y)⁻¹ = (x * c) * y * x⁻¹ * y⁻¹ * c⁻¹ := by group
    _ = (c * x) * y * x⁻¹ * y⁻¹ * c⁻¹ := by rw [h x]
    _ = (c * (x * y * x⁻¹ * y⁻¹)) * c⁻¹ := by group
    _ = ((x * y * x⁻¹ * y⁻¹) * c) * c⁻¹ := by rw [← h (x * y * x⁻¹ * y⁻¹)]
    _ = x * y * x⁻¹ * y⁻¹ := by group

theorem commutator_mul_center {S : Type*} [Group S] {s t : S} (hs : s ∈ Subgroup.center S)
    (ht : t ∈ Subgroup.center S) (a b : S) :
    (s * a) * (t * b) * (s * a)⁻¹ * (t * b)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hs' : ∀ x : S, x * s = s * x := fun x => Subgroup.mem_center_iff.mp hs x
  have ht' : ∀ x : S, x * t = t * x := fun x => Subgroup.mem_center_iff.mp ht x
  calc (s * a) * (t * b) * (s * a)⁻¹ * (t * b)⁻¹
      = s * (a * (t * b) * a⁻¹) * s⁻¹ * (b⁻¹ * t⁻¹) := by group
    _ = (a * (t * b) * a⁻¹) * (b⁻¹ * t⁻¹) := by rw [← hs']; group
    _ = t * (a * b * a⁻¹ * b⁻¹) * t⁻¹ := by
        rw [show a * (t * b) * a⁻¹ = a * t * b * a⁻¹ by group, ht' a]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [← ht']; group

theorem commutator_mul_comm_of_mem_center {G : Type*} [Group G] {a b y : G}
    (ha : a * y * a⁻¹ * y⁻¹ ∈ Subgroup.center G) (hb : b * y * b⁻¹ * y⁻¹ ∈ Subgroup.center G) :
    a * b * a⁻¹ * b⁻¹ * y = y * (a * b * a⁻¹ * b⁻¹) := by
  have hc : ∀ z ∈ Subgroup.center G, ∀ g : G, g * z * g⁻¹ = z := fun z hz g => by
    rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  have hcomm : ∀ z ∈ Subgroup.center G, ∀ g : G, g * z = z * g := fun z hz g =>
    Subgroup.mem_center_iff.mp hz g
  set z₁ := a * y * a⁻¹ * y⁻¹ with hz₁
  set z₂ := b * y * b⁻¹ * y⁻¹ with hz₂
  have hz₁' := (Subgroup.center G).inv_mem ha
  have hz₂' := (Subgroup.center G).inv_mem hb
  have key : a * b * a⁻¹ * b⁻¹ * y * (a * b * a⁻¹ * b⁻¹)⁻¹ * y⁻¹ =
      (a * b * a⁻¹) * (b⁻¹ * z₂⁻¹ * b⁻¹⁻¹) * (a * b * a⁻¹)⁻¹ *
        ((a * b) * (a⁻¹ * z₁⁻¹ * a⁻¹⁻¹) * (a * b)⁻¹) * (a * z₂ * a⁻¹) * z₁ := by
    rw [hz₁, hz₂]
    group
  rw [hc _ hz₂' b⁻¹, hc _ hz₂' _, hc _ hz₁' a⁻¹, hc _ hz₁' _, hc _ hb a] at key
  have h1 : a * b * a⁻¹ * b⁻¹ * y * (a * b * a⁻¹ * b⁻¹)⁻¹ * y⁻¹ = 1 := by
    rw [key, mul_assoc z₂⁻¹, ← hcomm _ hz₁' z₂]
    group
  rw [← commutatorElement_def, commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1

theorem conj_eq_conj_of_center_eq_bot {X : Type*} [Group X] (hZ : Subgroup.center X = ⊥) {a b : X}
    (h : MulAut.conj a = MulAut.conj b) : a = b := by
  have hc : b⁻¹ * a ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro z
    have hz : a * z * a⁻¹ = b * z * b⁻¹ := by
      simpa only [MulAut.conj_apply] using congrArg (fun φ : MulAut X => φ z) h
    calc z * (b⁻¹ * a) = b⁻¹ * (b * z * b⁻¹) * a := by group
      _ = b⁻¹ * (a * z * a⁻¹) * a := by rw [hz]
      _ = b⁻¹ * a * z := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact (inv_mul_eq_one.mp hc).symm

theorem conj_eq_one_iff_mem_center {X : Type*} [Group X] {x : X} :
    MulAut.conj x = 1 ↔ x ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    have h1 := congrArg (fun α : MulAut X => α y) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    calc y * x = (x * y * x⁻¹) * x := by rw [h1]
      _ = x * y := by group
  · intro h
    refine MulEquiv.ext fun y => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, ← h y, mul_inv_cancel_right]

theorem conj_inj_of_center_bot {K : Type} [Group K] (hZ : Subgroup.center K = ⊥) :
    Function.Injective (MulAut.conj : K →* MulAut K) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [← hZ, Subgroup.mem_center_iff]
  intro y
  have h := congrArg (fun φ : MulAut K => φ y) (MonoidHom.mem_ker.mp hx)
  simp only [MulAut.conj_apply, MulAut.one_apply] at h
  calc y * x = x * y * x⁻¹ * x := by rw [h]
    _ = x * y := by group

theorem conj_injective_of_center_bot {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, ← hZ]
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have h := congrArg (fun φ : MulAut G => φ g) (MonoidHom.mem_ker.1 hx)
  simp only [MulAut.conj_apply, MulAut.one_apply] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

theorem conj_ker_eq_center (X : Type*) [Group X] :
    (MulAut.conj : X →* MulAut X).ker = Subgroup.center X := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff, MulEquiv.ext_iff]
  simp only [MulAut.conj_apply, MulAut.one_apply]
  constructor
  · intro h g
    calc g * x = x * g * x⁻¹ * x := by rw [h g]
      _ = x * g := by group
  · intro h g
    rw [← h g]
    group

theorem conj_mul_central {G : Type*} [Group G] {z a x : G} (hz : z ∈ Subgroup.center G) :
    (z * a) * x * (z * a)⁻¹ = a * x * a⁻¹ := by
  have h := Subgroup.mem_center_iff.1 hz (a * x * a⁻¹)
  calc (z * a) * x * (z * a)⁻¹ = z * (a * x * a⁻¹) * z⁻¹ := by group
    _ = (a * x * a⁻¹) * z * z⁻¹ := by rw [← h]
    _ = a * x * a⁻¹ := by group

theorem conj_ne_one_of_center_eq_bot {M : Type} [Group M] (hcen : Subgroup.center M = ⊥)
    {w : M} (hw : w ≠ 1) : MulAut.conj w ≠ 1 := by
  intro h
  apply hw
  have hwc : w ∈ Subgroup.center M := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 := congrArg (fun φ : MulAut M => φ g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    calc g * w = w * g * w⁻¹ * w := by rw [h1]
      _ = w * g := by group
  rwa [hcen, Subgroup.mem_bot] at hwc

theorem conj_pow_eq_of_central {G : Type*} [Group G] {x k z : G}
    (hz : z ∈ Subgroup.center G) (hxk : x * k * x⁻¹ = z * k) :
    ∀ n : ℕ, x ^ n * k * (x ^ n)⁻¹ = z ^ n * k
  | 0 => by simp
  | n + 1 => by
    have hc : x * z ^ n = z ^ n * x := Subgroup.mem_center_iff.1 (Subgroup.pow_mem _ hz n) x
    calc x ^ (n + 1) * k * (x ^ (n + 1))⁻¹ = x * (x ^ n * k * (x ^ n)⁻¹) * x⁻¹ := by
          rw [pow_succ']; group
      _ = x * z ^ n * k * x⁻¹ := by rw [conj_pow_eq_of_central hz hxk n]; group
      _ = z ^ n * (x * k * x⁻¹) := by rw [hc]; group
      _ = z ^ (n + 1) * k := by rw [hxk, pow_succ, mul_assoc]

theorem eq_of_act_eq {X : Type} [Group X] {K : Subgroup X} (hZ : Subgroup.center ↥K = ⊥)
    {k k' : X} (hk : k ∈ K) (hk' : k' ∈ K) (h : ∀ c ∈ K, k * c * k⁻¹ = k' * c * k'⁻¹) :
    k = k' := by
  have hmem : (⟨k⁻¹ * k', K.mul_mem (K.inv_mem hk) hk'⟩ : ↥K) ∈ Subgroup.center ↥K := by
    rw [Subgroup.mem_center_iff]
    intro c
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    calc (c : X) * (k⁻¹ * k') = k⁻¹ * (k * c * k⁻¹) * k' := by group
      _ = k⁻¹ * (k' * c * k'⁻¹) * k' := by rw [h c c.2]
      _ = k⁻¹ * k' * c := by group
  rw [hZ, Subgroup.mem_bot] at hmem
  exact inv_mul_eq_one.mp (congrArg Subtype.val hmem)

theorem eq_of_conj_eq_conj {Q : Type} [Group Q] (hZ : Subgroup.center Q = ⊥) {u v : Q}
    (h : (MulAut.conj u : MulAut Q) = MulAut.conj v) : u = v := by
  have hc : v⁻¹ * u ∈ Subgroup.center Q := by
    rw [Subgroup.mem_center_iff]
    intro q
    have h1 := congrArg (fun φ : MulAut Q => φ q) h
    simp only [MulAut.conj_apply] at h1
    calc q * (v⁻¹ * u) = v⁻¹ * (v * q * v⁻¹) * u := by group
      _ = v⁻¹ * (u * q * u⁻¹) * u := by rw [h1]
      _ = v⁻¹ * u * q := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact (inv_mul_eq_one.mp hc).symm

theorem eq_of_conj_eq_of_center_eq_bot {G : Type*} [Group G] {L : Subgroup G}
    (hcen : Subgroup.center ↥L = ⊥) {x y : G} (hx : x ∈ L) (hy : y ∈ L)
    (h : ∀ l ∈ L, x * l * x⁻¹ = y * l * y⁻¹) : x = y := by
  have hz : (⟨x⁻¹ * y, L.mul_mem (L.inv_mem hx) hy⟩ : ↥L) ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro l
    apply Subtype.ext
    calc (l : G) * (x⁻¹ * y) = x⁻¹ * (x * l * x⁻¹) * y := by group
      _ = x⁻¹ * (y * l * y⁻¹) * y := by rw [h l l.2]
      _ = x⁻¹ * y * l := by group
  rw [hcen, Subgroup.mem_bot] at hz
  exact inv_mul_eq_one.1 (congrArg Subtype.val hz)

open scoped commutatorElement in
open Subgroup in
theorem eq_one_of_center_eq_bot {Z : Type} [Group Z] {M : Subgroup Z} (hcen : center ↥M = ⊥)
    {z : Z} (hzM : z ∈ M) (hzc : ∀ c ∈ M, c * z = z * c) : z = 1 := by
  have hmem : (⟨z, hzM⟩ : ↥M) ∈ center ↥M := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hzc g g.2)
  rw [hcen, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem eq_one_of_conj_eq_one {C : Type*} [Group C] (hZ : Subgroup.center C = ⊥) {g : C}
    (h : (MulAut.conj g : MulAut C) = 1) : g = 1 := by
  have hc : g ∈ Subgroup.center C := Subgroup.mem_center_iff.2 fun y => by
    have := congrArg (fun φ : MulAut C => φ y) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  rw [hZ] at hc
  exact hc

theorem eq_one_of_conj_eq_one' {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) {z : G}
    (h : MulAut.conj z = 1) : z = 1 := by
  have hz : z ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg (fun φ : MulAut G => φ g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  rw [hZ, Subgroup.mem_bot] at hz
  exact hz

open Subgroup in
theorem eq_one_of_forall_commute_conj {L₀ : Type} [Group L₀] (hZ : center L₀ = ⊥)
    {φ : MulAut L₀} (h : ∀ s : L₀, φ * MulAut.conj s = MulAut.conj s * φ) : φ = 1 := by
  refine MulEquiv.ext fun s => ?_
  have hc : ∀ y : L₀, φ s * y * (φ s)⁻¹ = s * y * s⁻¹ := by
    intro y
    have h1 := congrArg (fun f : MulAut L₀ => f (φ.symm y)) (h s)
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulEquiv.apply_symm_apply] at h1
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, map_inv] at h1
    exact h1
  have hcen : s⁻¹ * φ s ∈ center L₀ := by
    rw [Subgroup.mem_center_iff]
    intro y
    have := hc y
    calc y * (s⁻¹ * φ s) = s⁻¹ * (s * y * s⁻¹) * φ s := by group
      _ = s⁻¹ * (φ s * y * (φ s)⁻¹) * φ s := by rw [this]
      _ = s⁻¹ * φ s * y := by group
  rw [hZ, Subgroup.mem_bot] at hcen
  rw [MulAut.one_apply]
  calc φ s = s * (s⁻¹ * φ s) := by group
    _ = s := by rw [hcen, mul_one]

theorem exists_lift_order_three {J A : Type*} [Group J] [Group A] (ψ : J →* A)
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center J) {a g : A}
    (ha : a ^ 3 = 1) (hg : g * a * g⁻¹ = a⁻¹) : ∃ x : J, ψ x = a ∧ x ^ 3 = 1 := by
  obtain ⟨x₀, rfl⟩ := hψ a
  obtain ⟨w, rfl⟩ := hψ g
  have hzk : x₀ ^ 3 ∈ ψ.ker := by rw [MonoidHom.mem_ker, map_pow]; exact ha
  have huk : x₀ * (w * x₀ * w⁻¹) ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, hg]
    exact mul_inv_cancel _
  have hconj : w * x₀ * w⁻¹ = x₀⁻¹ * (x₀ * (w * x₀ * w⁻¹)) := (inv_mul_cancel_left _ _).symm
  have hzz : x₀ ^ 3 * x₀ ^ 3 = (x₀ * (w * x₀ * w⁻¹)) ^ 3 := by
    have h1 : w * x₀ ^ 3 * w⁻¹ = x₀ ^ 3 := by
      rw [Subgroup.mem_center_iff.1 (hker hzk) w, mul_inv_cancel_right]
    have h2 : (w * x₀ * w⁻¹) ^ 3 = x₀⁻¹ ^ 3 * (x₀ * (w * x₀ * w⁻¹)) ^ 3 := by
      conv_lhs => rw [hconj]
      exact Commute.mul_pow (Subgroup.mem_center_iff.1 (hker huk) x₀⁻¹) 3
    rw [conj_pow, h1, inv_pow] at h2
    exact eq_inv_mul_iff_mul_eq.1 h2
  have hvk : x₀ ^ 3 * (x₀ * (w * x₀ * w⁻¹))⁻¹ ∈ ψ.ker := mul_mem hzk (inv_mem huk)
  have hv : (x₀ ^ 3 * (x₀ * (w * x₀ * w⁻¹))⁻¹) ^ 3 = x₀ ^ 3 := by
    rw [Commute.mul_pow (Subgroup.mem_center_iff.1 (hker (inv_mem huk)) (x₀ ^ 3)) 3, inv_pow,
      ← hzz]
    group
  refine ⟨x₀ * (x₀ ^ 3 * (x₀ * (w * x₀ * w⁻¹))⁻¹)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, MonoidHom.mem_ker.1 hvk, inv_one, mul_one]
  · rw [Commute.mul_pow (Subgroup.mem_center_iff.1 (hker (inv_mem hvk)) x₀) 3, inv_pow, hv]
    group

open Subgroup in
theorem exists_mul_ne_of_center_eq_bot {Y : Type} [Group Y] [Nontrivial Y]
    (hZ : center Y = ⊥) : ∃ a b : Y, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := exists_ne (1 : Y)
  have : x ∈ center Y := Subgroup.mem_center_iff.2 fun g => (hcon x g).symm
  rw [hZ, Subgroup.mem_bot] at this
  exact hx this

theorem exists_ne_comm_of_center_eq_bot {G : Type*} [Group G] [Nontrivial G]
    (h : Subgroup.center G = ⊥) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  have : Subgroup.center G = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_center_iff.mpr fun g => hcomm g x
  rw [h] at this
  exact (bot_ne_top : (⊥ : Subgroup G) ≠ ⊤) this

theorem fix_of_commute_conj {X : Type*} [Group X] (hZ : Subgroup.center X = ⊥)
    {α : MulAut X} {p : X} (hc : α * MulAut.conj p = MulAut.conj p * α) : α p = p := by
  have hmem : p⁻¹ * α p ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro y
    have h1 := congrArg (fun f : MulAut X => f (α.symm y)) hc
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
      at h1
    calc y * (p⁻¹ * α p) = (p⁻¹ * (p * y * p⁻¹) * p) * (p⁻¹ * α p) := by group
      _ = (p⁻¹ * (α p * y * (α p)⁻¹) * p) * (p⁻¹ * α p) := by rw [h1]
      _ = (p⁻¹ * α p) * y := by group
  rw [hZ, Subgroup.mem_bot] at hmem
  exact (inv_mul_eq_one.mp hmem).symm

theorem ggQTwoE6_conj_injective_of_center_eq_bot {G : Type} [Group G] {L : Subgroup G}
    (hZ : Subgroup.center ↥L = ⊥) :
    Function.Injective (MulAut.conj : ↥L →* MulAut ↥L) := by
  intro a b hab
  have h : b⁻¹ * a ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro z
    have h1 := congrArg (fun f : MulAut ↥L => f z) hab
    rw [MulAut.conj_apply, MulAut.conj_apply] at h1
    calc z * (b⁻¹ * a) = b⁻¹ * (b * z * b⁻¹) * a := by group
      _ = b⁻¹ * (a * z * a⁻¹) * a := by rw [← h1]
      _ = (b⁻¹ * a) * z := by group
  rw [hZ, Subgroup.mem_bot] at h
  calc a = b * (b⁻¹ * a) := by group
    _ = b := by rw [h, mul_one]

theorem i269s_conj_eq_one_iff {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) {y : G} :
    MulAut.conj y = 1 ↔ y = 1 := by
  constructor
  · intro hy
    have hc : y ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have h := congrArg (fun φ : MulAut G => φ g) hy
      simp only [MulAut.conj_apply, MulAut.one_apply] at h
      exact (mul_inv_eq_iff_eq_mul.1 h).symm
    rw [hZ, Subgroup.mem_bot] at hc
    exact hc
  · rintro rfl
    rw [map_one]

theorem ii4_conj_eq_one_iff_mem_center {G : Type} [Group G] {g : G} :
    MulAut.conj g = 1 ↔ g ∈ Subgroup.center G := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro z
    have hz := congrArg (fun φ : MulAut G => φ z) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at hz
    rw [mul_inv_eq_iff_eq_mul] at hz
    exact hz.symm
  · intro h
    ext z
    rw [Subgroup.mem_center_iff] at h
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h z, mul_inv_cancel_right]

open scoped commutatorElement in
open Subgroup in
theorem ka_pl5_sq_fixed {G : Type*} [Group G] (θ : MulAut G) {Z : Subgroup G}
    (hZ : Z ≤ center G) (hθ2 : ∀ x, θ (θ x) = x) (hZθ : ∀ z ∈ Z, θ z = z) {g : G}
    (hg : g⁻¹ * θ g ∈ Z) : θ (g * g) = g * g := by
  obtain ⟨t, htdef⟩ : ∃ t : G, t = g⁻¹ * θ g := ⟨_, rfl⟩
  have ht : t ∈ Z := htdef ▸ hg
  have hθg : θ g = g * t := by rw [htdef]; group
  have hθt : θ t = t := hZθ t ht
  have htc : ∀ x : G, x * t = t * x := fun x => Subgroup.mem_center_iff.mp (hZ ht) x
  have h1 : g = g * t * t := by
    calc g = θ (θ g) := (hθ2 g).symm
      _ = θ (g * t) := congrArg θ hθg
      _ = θ g * θ t := map_mul θ g t
      _ = g * t * t := by rw [hθg, hθt]
  have htt : t * t = 1 := by
    refine mul_left_cancel (a := g) ?_
    rw [mul_one, ← mul_assoc]
    exact h1.symm
  rw [map_mul, hθg]
  calc g * t * (g * t) = g * (t * g) * t := by group
    _ = g * (g * t) * t := by rw [← htc g]
    _ = g * g * (t * t) := by group
    _ = g * g := by rw [htt, mul_one]

theorem kdSporC_center_eq_bot_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : Subgroup.center X = ⊥) : Subgroup.center Y = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  have hx : e.symm y ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff] at hy ⊢
    intro x
    have := hy (e x)
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, this]
  rw [h, Subgroup.mem_bot] at hx
  rw [Subgroup.mem_bot, ← MulEquiv.apply_symm_apply e y, hx, map_one]

theorem ker_eq_center_of_surjective {K S : Type*} [Group K] [Group S] (f : K →* S)
    (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center K)
    (hS : Subgroup.center S = ⊥) : f.ker = Subgroup.center K := by
  refine le_antisymm hker ?_
  intro z hz
  rw [MonoidHom.mem_ker]
  have h : f z ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro s
    obtain ⟨k, rfl⟩ := hf s
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz k]
  rw [hS, Subgroup.mem_bot] at h
  exact h

theorem ker_eq_center_of_surjective_of_center_eq_bot {L' R : Type*} [Group L'] [Group R] {ψ : L' →* R}
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center L')
    (hZ : Subgroup.center R = ⊥) : ψ.ker = Subgroup.center L' := by
  refine le_antisymm hker fun z hz => ?_
  have h1 : ψ z ∈ Subgroup.center R := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨l, rfl⟩ := hψ g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz l]
  rw [hZ, Subgroup.mem_bot] at h1
  exact h1

theorem map_center_equiv {A B : Type} [Group A] [Group B] (φ : A ≃* B) :
    (Subgroup.center A).map φ.toMonoidHom = Subgroup.center B := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    obtain ⟨a, rfl⟩ := φ.surjective g
    simpa using congrArg φ (hx a)
  · intro hy
    refine ⟨φ.symm y, ?_, by simp⟩
    rw [Subgroup.mem_center_iff] at hy ⊢
    intro g
    apply φ.injective
    simpa using hy (φ g)

theorem map_center_le_center_of_surjective {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) : (Subgroup.center X).map f ≤ Subgroup.center Y := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨y, rfl⟩ := hf y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]

open Subgroup in
theorem map_center_mulAut {K : Type*} [Group K] (τ : MulAut K) :
    (center K).map τ.toMonoidHom = center K :=
  characteristic_iff_map_eq.mp inferInstance τ

open scoped IsMulCommutative in
open scoped commutatorElement in
open Subgroup in
theorem map_center_normal {G : Type*} [Group G] (L : Subgroup G) [L.Normal] :
    ((center ↥L).map L.subtype).Normal := by
  constructor
  rintro _ ⟨c, hc, rfl⟩ g
  have hgL : g * (c : G) * g⁻¹ ∈ L := (inferInstance : L.Normal).conj_mem (c : G) c.2 g
  refine ⟨⟨g * (c : G) * g⁻¹, hgL⟩, Subgroup.mem_center_iff.mpr fun l => ?_, rfl⟩
  have hl : g⁻¹ * (l : G) * g ∈ L := by
    have := (inferInstance : L.Normal).conj_mem (l : G) l.2 g⁻¹
    simpa using this
  have hcc := Subgroup.mem_center_iff.mp hc ⟨g⁻¹ * (l : G) * g, hl⟩
  have hcc' : (c : G) * (g⁻¹ * (l : G) * g) = (g⁻¹ * (l : G) * g) * (c : G) :=
    congrArg Subtype.val hcc.symm
  apply Subtype.ext
  show (l : G) * (g * (c : G) * g⁻¹) = g * (c : G) * g⁻¹ * (l : G)
  calc (l : G) * (g * (c : G) * g⁻¹) = g * ((g⁻¹ * (l : G) * g) * (c : G)) * g⁻¹ := by group
    _ = g * ((c : G) * (g⁻¹ * (l : G) * g)) * g⁻¹ := by rw [hcc']
    _ = g * (c : G) * g⁻¹ * (l : G) := by group

theorem map_mem_center_of_surj {Q X : Type*} [Group Q] [Group X] (π : Q →* X)
    (hπ : Function.Surjective π) {q : Q} (hq : q ∈ Subgroup.center Q) :
    π q ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨y, rfl⟩ := hπ x
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hq y]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem map_mem_center_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {z : G} (hz : z ∈ center G) : f z ∈ center H := by
  rw [mem_center_iff] at hz ⊢
  intro h
  obtain ⟨g, rfl⟩ := hf h
  rw [← map_mul, ← map_mul, hz g]

theorem mem_center_equiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    g ∈ Subgroup.center G ↔ e g ∈ Subgroup.center H := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro hg k
    have := congrArg e (hg (e.symm k))
    simpa using this
  · intro hg k
    apply e.injective
    simpa using hg (e k)

theorem mem_center_iff_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (a : A) :
    e a ∈ Subgroup.center B ↔ a ∈ Subgroup.center A := by
  rw [← Subgroup.map_center_eq e]
  exact Subgroup.mem_map_iff_mem e.injective

theorem mem_center_mulEquiv {G G' : Type} [Group G] [Group G'] (η : G ≃* G') {x : G} :
    η x ∈ Subgroup.center G' ↔ x ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h g
    have := h (η g)
    apply η.injective
    simpa using this
  · intro h g'
    obtain ⟨g, rfl⟩ := η.surjective g'
    rw [← map_mul, ← map_mul, h g]

theorem mem_center_mulEquiv_iff {G H : Type} [Group G] [Group H] (e : G ≃* H) (x : G) :
    e x ∈ Subgroup.center H ↔ x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h g
    apply e.injective
    rw [map_mul, map_mul]
    exact h (e g)
  · intro h y
    obtain ⟨g, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h g]

theorem mem_center_of_conj {G : Type*} [Group G] {g w : G}
    (h : g * w * g⁻¹ ∈ Subgroup.center G) : w ∈ Subgroup.center G := by
  have := (inferInstance : (Subgroup.center G).Normal).conj_mem _ h g⁻¹
  simpa [mul_assoc] using this

theorem mem_center_of_conj_eq_one {X : Type*} [Group X] {k : X} (h : MulAut.conj k = 1) :
    k ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  intro y
  have := congrArg (fun φ : MulAut X => φ y) h
  simp only [MulAut.conj_apply, MulAut.one_apply] at this
  exact (mul_inv_eq_iff_eq_mul.mp this).symm

theorem mem_center_of_equiv {G H : Type*} [Group G] [Group H] (φ : G ≃* H) {z : G}
    (hz : φ z ∈ Subgroup.center H) : z ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro g
  apply φ.injective
  rw [map_mul, map_mul, hz (φ g)]

theorem mem_center_of_mulEquiv {H Q : Type*} [Group H] [Group Q] (f : H ≃* Q) {x : H}
    (hx : ∀ h : H, h * x = x * h) : f x ∈ Subgroup.center Q := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨h, rfl⟩ := f.surjective q
  rw [← map_mul, ← map_mul, hx h]

theorem mem_map_subtype_center {M : Type*} [Group M] (Q : Subgroup M) (τ : M) :
    τ ∈ (Subgroup.center Q).map Q.subtype ↔ τ ∈ Q ∧ ∀ q ∈ Q, q * τ = τ * q := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c.2, fun q hq => ?_⟩
    have := Subgroup.mem_center_iff.1 hc ⟨q, hq⟩
    exact congrArg Subtype.val this
  · rintro ⟨hτ, hc⟩
    refine ⟨⟨τ, hτ⟩, Subgroup.mem_center_iff.2 fun g => Subtype.ext (hc g g.2), rfl⟩

theorem mem_normalizer_of_mem_center {Q : Type} [Group Q] {L : Subgroup Q} {e : Q}
    (he : e ∈ Subgroup.center Q) : e ∈ Subgroup.normalizer (L : Set Q) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have h1 : e * h * e⁻¹ = h := by
    rw [← (Subgroup.mem_center_iff.mp he h)]
    group
  rw [h1]

open scoped commutatorElement in
open Subgroup in
theorem mulAut_conj_eq_one_iff {H : Type} [Group H] (c : H) : MulAut.conj c = 1 ↔ c ∈ center H := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h g
    have h1 := congrArg (fun f : MulAut H => f g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  · intro h
    ext g
    simp only [MulAut.conj_apply, MulAut.one_apply]
    calc c * g * c⁻¹ = g * c * c⁻¹ := by rw [← h g]
      _ = g := by group

theorem mulAut_mem_center_iff {G : Type*} [Group G] (ψ : MulAut G) (l : G) :
    ψ l ∈ Subgroup.center G ↔ l ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h g
    apply ψ.injective
    simpa using h (ψ g)
  · intro h g
    obtain ⟨g', rfl⟩ := ψ.surjective g
    rw [← map_mul, ← map_mul, h g']

theorem mulEquiv_mem_center {H : Type*} [Group H] (σ : H ≃* H) {c : H}
    (hc : c ∈ Subgroup.center H) : σ c ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro y
  obtain ⟨y', rfl⟩ := σ.surjective y
  rw [← map_mul, ← map_mul, hc y']

theorem mul_pow_three_of_central {G : Type*} [Group G] {s t : G}
    (hk : s * t * s⁻¹ * t⁻¹ ∈ Subgroup.center G) (ht : t ^ 3 ∈ Subgroup.center G) :
    (s * t) ^ 3 = s ^ 3 * t ^ 3 := by
  set c := (s * t * s⁻¹ * t⁻¹)⁻¹ with hcdef
  have hc : ∀ x : G, x * c = c * x := fun x =>
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hk) x
  have htc : ∀ x : G, x * t ^ 3 = t ^ 3 * x := fun x => Subgroup.mem_center_iff.mp ht x
  have hcomm : ∀ x y : G, x * (c * y) = c * (x * y) := fun x y => by
    rw [← mul_assoc, hc x, mul_assoc]
  have hts : t * s = c * (s * t) := by rw [hcdef]; group
  have hst : s * t * s⁻¹ = c⁻¹ * t := by rw [hcdef]; group
  have hc3 : c ^ 3 = 1 := by
    have h1 : s * t ^ 3 * s⁻¹ = (c⁻¹ * t) ^ 3 := by rw [← hst, conj_pow]
    have h2 : (c⁻¹ * t) ^ 3 = c⁻¹ ^ 3 * t ^ 3 :=
      Commute.mul_pow (Commute.inv_left (hc t).symm) 3
    have h3 : s * t ^ 3 * s⁻¹ = t ^ 3 := by rw [htc s]; group
    have h4 : c⁻¹ ^ 3 * t ^ 3 = t ^ 3 := by rw [← h2, ← h1, h3]
    have h5 : c⁻¹ ^ 3 = 1 := by
      calc c⁻¹ ^ 3 = c⁻¹ ^ 3 * t ^ 3 * (t ^ 3)⁻¹ := by group
        _ = 1 := by rw [h4]; group
    rw [inv_pow] at h5
    exact inv_eq_one.mp h5
  calc (s * t) ^ 3 = s * (t * s) * (t * s) * t := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = s * (c * (s * t)) * (c * (s * t)) * t := by rw [hts]
    _ = c * c * (s * s * (t * s) * t * t) := by
        simp only [mul_assoc, hcomm]
    _ = c * c * (s * s * (c * (s * t)) * t * t) := by rw [hts]
    _ = c ^ 3 * (s ^ 3 * t ^ 3) := by
        simp only [mul_assoc, hcomm, pow_succ, pow_zero, one_mul]
    _ = s ^ 3 * t ^ 3 := by rw [hc3, one_mul]

theorem mul_self_eq_one_of_conj {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥) {g : G}
    (h : MulAut.conj g * MulAut.conj g = 1) : g * g = 1 := by
  have hc : g * g ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun x => by
    have hx := congrArg (fun φ : MulAut G => φ x) h
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.one_apply] at hx
    calc x * (g * g) = g * (g * x * g⁻¹) * g⁻¹ * (g * g) := by rw [hx]
      _ = g * g * x := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact hc

theorem not_mem_center_map {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {a : X}
    (ha : a ∉ Subgroup.center X) : e a ∉ Subgroup.center Y := by
  intro h
  apply ha
  rw [Subgroup.mem_center_iff] at h ⊢
  intro g
  apply e.injective
  rw [map_mul, map_mul]
  exact h (e g)

theorem pow_eq_one_of_conj_pow {S : Type} [Group S] (hcen : Subgroup.center S = ⊥)
    {a : S} {p : ℕ} (h : MulAut.conj a ^ p = 1) : a ^ p = 1 := by
  have hc : a ^ p ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro z
    have hz := DFunLike.congr_fun (show MulAut.conj (a ^ p) = 1 by rw [map_pow, h]) z
    rw [MulAut.conj_apply, MulAut.one_apply] at hz
    exact (mul_inv_eq_iff_eq_mul.mp hz).symm
  rw [hcen] at hc
  exact Subgroup.mem_bot.mp hc

theorem pow_eq_one_of_conj_pow_d4cls {S : Type} [Group S] (hZ : Subgroup.center S = ⊥) {p : ℕ}
    {a : S} (h : MulAut.conj a ^ p = 1) : a ^ p = 1 := by
  have hc : a ^ p ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 := congrArg (fun φ : MulAut S => φ g)
      (show MulAut.conj (a ^ p) = 1 by rw [map_pow]; exact h)
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    calc g * a ^ p = a ^ p * g * (a ^ p)⁻¹ * a ^ p := by rw [h1]
      _ = a ^ p * g := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact hc

theorem r9_ker_eq_center_of_surjective {P C : Type*} [Group P] [Group C] (ρ : P →* C)
    (hρ : Function.Surjective ρ) (hkc : ∀ z ∈ ρ.ker, ∀ u : P, z * u = u * z)
    (hC : Subgroup.center C = ⊥) : ρ.ker = Subgroup.center P := by
  ext z
  constructor
  · intro hz
    rw [Subgroup.mem_center_iff]
    intro u
    exact (hkc z hz u).symm
  · intro hz
    have h : ρ z ∈ Subgroup.center C := by
      rw [Subgroup.mem_center_iff]
      intro c
      obtain ⟨u, rfl⟩ := hρ c
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz u]
    rw [hC, Subgroup.mem_bot] at h
    exact h

section

open Matrix
variable {J : Type} {P : Type} [Group J] [Group P]

theorem exc3_ker_eq_center (φ : J →* P) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center J) (hZ : Subgroup.center P = ⊥) :
    φ.ker = Subgroup.center J := by
  refine le_antisymm hker fun z hz => ?_
  have hc : φ z ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨j, rfl⟩ := hφ y
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hz) j]
  rw [hZ, Subgroup.mem_bot] at hc
  exact hc

end

section

open Subgroup
variable {E : Type*} {Q : Type*} [Group E] [Group Q]

theorem ker_le_ker_comp_of_eq_center (p : E →* Q) (hker : p.ker = center E) (γ : MulAut E) :
    p.ker ≤ (p.comp γ.toMonoidHom).ker := by
  intro z hz
  rw [hker, mem_center_iff] at hz
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← MonoidHom.mem_ker,
    hker, mem_center_iff]
  intro w
  obtain ⟨w', rfl⟩ := γ.surjective w
  rw [← map_mul, ← map_mul, hz w']

end

section

open Subgroup
variable {G : Type} [Group G]

theorem eq_one_of_comm_of_center {L : Subgroup G} (hZ : center L = ⊥) {x : G} (hx : x ∈ L)
    (h : ∀ y ∈ L, x * y = y * x) : x = 1 := by
  have hc : (⟨x, hx⟩ : ↥L) ∈ center L :=
    mem_center_iff.mpr fun g => Subtype.ext (h g g.2).symm
  rw [hZ, mem_bot] at hc
  exact congrArg Subtype.val hc

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commute_of_mem_center_map {D : Subgroup G} {z : G}
    (hz : z ∈ (center D).map D.subtype) {d : G} (hd : d ∈ D) : d * z = z * d := by
  obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
  exact congrArg Subtype.val (mem_center_iff.mp hc ⟨d, hd⟩)

end

section

open Subgroup
variable {H : Type*} [Group H]

theorem mulEquiv_apply_mem_center {K : Type*} [Group K] (ρ : H ≃* K) {z : H}
    (hz : z ∈ center H) : ρ z ∈ center K := by
  rw [mem_center_iff] at hz ⊢
  intro g
  obtain ⟨h, rfl⟩ := ρ.surjective g
  rw [← map_mul, ← map_mul, hz h]

end

section

open Subgroup
variable {S : Type} [Group S]

theorem map_center_aut (α : MulAut S) : (center S).map α.toMonoidHom = center S := by
  simp

end

section

open Subgroup
variable {Y₀ : Type} [Group Y₀]

theorem map_mem_center_iff (β : MulAut Y₀) (y : Y₀) : β y ∈ center Y₀ ↔ y ∈ center Y₀ := by
  rw [mem_center_iff, mem_center_iff]
  constructor
  · intro h k
    apply β.injective
    rw [map_mul, map_mul, h]
  · intro h k
    obtain ⟨k, rfl⟩ := β.surjective k
    rw [← map_mul, ← map_mul, h]

end

section

open scoped commutatorElement
open Subgroup
variable {E : Type*} [Group E] {C : Subgroup E}

theorem comm_of_mem_center (hC : C ≤ center E) {c : E} (hc : c ∈ C) (g : E) : c * g = g * c :=
  (mem_center_iff.mp (hC hc) g).symm

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem central_comm {z : G} (hz : z ∈ Subgroup.center G) (c : G) : z * c = c * z :=
  (Subgroup.mem_center_iff.mp hz c).symm

theorem conj_central {c : G} (hc : c ∈ center G) (y : G) : y * c * y⁻¹ = c := by
  rw [mem_center_iff.mp hc y, mul_inv_cancel_right]

theorem conj_eq_self_of_mem_center (g : G) {a : G} (ha : a ∈ center G) : g * a * g⁻¹ = a := by
  rw [mem_center_iff.mp ha g, mul_inv_cancel_right]

end

section

open scoped commutatorElement
open Subgroup
variable {L : Type} [Group L]

theorem aut_mem_center (σ : MulAut L) {y : L} (hy : y ∈ center L) : σ y ∈ center L := by
  rw [mem_center_iff] at hy ⊢
  intro g
  have h := congrArg σ (hy (σ.symm g))
  simpa using h

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem inner_mul_self_eq_one {L : Subgroup G} {z l : G} (hZ : Subgroup.center ↥L = ⊥) (hz2 : z ^ 2 = 1)
    (hl : l ∈ L) (h : ∀ x ∈ L, z⁻¹ * x * z = l⁻¹ * x * l) : l * l = 1 := by
  have hzz : z * z = 1 := by rw [← pow_two]; exact hz2
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hzz
  have hc : ∀ x ∈ L, (l * l) * x = x * (l * l) := by
    intro x hx
    have hy : z⁻¹ * x * z = l⁻¹ * x * l := h x hx
    have hyL : l⁻¹ * x * l ∈ L := L.mul_mem (L.mul_mem (L.inv_mem hl) hx) hl
    have h1 : z⁻¹ * (z⁻¹ * x * z) * z = x := by
      rw [hzinv]
      calc z * (z * x * z) * z = (z * z) * x * (z * z) := by group
        _ = x := by rw [hzz]; group
    have h2 : z⁻¹ * (z⁻¹ * x * z) * z = l⁻¹ * (l⁻¹ * x * l) * l := by
      rw [hy]
      exact h _ hyL
    have h3 : x = (l * l)⁻¹ * x * (l * l) := by
      calc x = l⁻¹ * (l⁻¹ * x * l) * l := h1.symm.trans h2
        _ = (l * l)⁻¹ * x * (l * l) := by group
    calc (l * l) * x = (l * l) * ((l * l)⁻¹ * x * (l * l)) := by rw [← h3]
      _ = x * (l * l) := by group
  have hmem : (⟨l * l, L.mul_mem hl hl⟩ : ↥L) ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hc g g.2).symm
  rw [hZ] at hmem
  exact congrArg Subtype.val (Subgroup.mem_bot.1 hmem)

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem commute_of_mem_center {z : H} (hz : z ∈ Subgroup.center H) (a : H) : Commute z a :=
  (Subgroup.mem_center_iff.mp hz a).symm

end

section

open scoped commutatorElement
variable {K : Type*} [Group K]

theorem mulAut_mem_center (f : MulAut K) {z : K} (hz : z ∈ Subgroup.center K) :
    f z ∈ Subgroup.center K := by
  rw [← Subgroup.map_center_eq f]
  exact ⟨z, hz, rfl⟩

end

section

open scoped commutatorElement
variable {X : Type*} {J : Type*} [Group X] [Group J]

theorem commute_of_mem_ker {π : X →* J} (hker : π.ker ≤ Subgroup.center X) {c : X}
    (hc : c ∈ π.ker) (b : X) : Commute c b :=
  (Subgroup.mem_center_iff.1 (hker hc) b).symm

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

theorem pow_conj_eq_of_central {x y : Y} (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Y)
    (n : ℕ) : x ^ n * y * (x ^ n)⁻¹ = (x * y * x⁻¹ * y⁻¹) ^ n * y := by
  set c := x * y * x⁻¹ * y⁻¹ with hcdef
  have hxy : x * y * x⁻¹ = c * y := by rw [hcdef]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have hcn : c ^ n ∈ Subgroup.center Y := Subgroup.pow_mem _ hc n
    calc x ^ (n + 1) * y * (x ^ (n + 1))⁻¹ = x * (x ^ n * y * (x ^ n)⁻¹) * x⁻¹ := by group
      _ = x * (c ^ n * y) * x⁻¹ := by rw [ih]
      _ = c ^ n * (x * y * x⁻¹) := by
          rw [← mul_assoc x, Subgroup.mem_center_iff.mp hcn x]
          group
      _ = c ^ (n + 1) * y := by rw [hxy]; group

end

section

variable {E : Type u} [Group E]

theorem central_subgroupOf_le_center (A R : Subgroup E)
    (hA : A ≤ Subgroup.center E) : A.subgroupOf R ≤ Subgroup.center R := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro r
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp (hA ha)) (r : E)

end

section

variable {G : Type*} [Group G]

theorem map_center_conj (P : Subgroup G) (x : G) :
    (Subgroup.center (P.map (MulAut.conj x).toMonoidHom)).map
        (P.map (MulAut.conj x).toMonoidHom).subtype =
      ((Subgroup.center P).map P.subtype).map (MulAut.conj x).toMonoidHom := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩⟩, hc, rfl⟩
    refine ⟨z, ⟨⟨z, hz⟩, fun w => ?_, rfl⟩, rfl⟩
    have := hc ⟨(MulAut.conj x).toMonoidHom w, w, w.2, rfl⟩
    have := congrArg Subtype.val this
    simp only [Subgroup.coe_mul, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    have h2 := congrArg (fun t => x⁻¹ * t * x) this
    simpa [mul_assoc] using h2
  · rintro ⟨_, ⟨z, hc, rfl⟩, rfl⟩
    refine ⟨⟨(MulAut.conj x).toMonoidHom z, z, z.2, rfl⟩, fun w => ?_, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩⟩ := w
    have e : v * (z : G) = z * v := congrArg Subtype.val (hc ⟨v, hv⟩)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc x * v * x⁻¹ * (x * z * x⁻¹) = x * (v * z) * x⁻¹ := by group
      _ = x * (z * v) * x⁻¹ := by rw [e]
      _ = x * z * x⁻¹ * (x * v * x⁻¹) := by group

theorem pow_mul_pow_comm {x y ω : G} (hω : ω ∈ Subgroup.center G) (hxy : x * y = ω * (y * x))
    (a b : ℕ) : x ^ a * y ^ b = ω ^ (a * b) * (y ^ b * x ^ a) := by
  have hc : ∀ (n : ℕ) (g : G), g * ω ^ n = ω ^ n * g := fun n g =>
    Subgroup.mem_center_iff.1 (Subgroup.pow_mem _ hω n) g
  have hcω : ∀ g : G, g * ω = ω * g := fun g => by simpa using hc 1 g
  have step1 : ∀ b : ℕ, x * y ^ b = ω ^ b * (y ^ b * x) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      have e1 : y ^ b * (ω * (y * x)) = ω * (y ^ b * (y * x)) := by
        rw [← mul_assoc, hcω, mul_assoc]
      calc x * y ^ (b + 1) = (x * y ^ b) * y := by rw [pow_succ, mul_assoc]
        _ = (ω ^ b * (y ^ b * x)) * y := by rw [ih]
        _ = ω ^ b * (y ^ b * (x * y)) := by simp only [mul_assoc]
        _ = ω ^ b * (y ^ b * (ω * (y * x))) := by rw [hxy]
        _ = ω ^ b * (ω * (y ^ b * (y * x))) := by rw [e1]
        _ = ω ^ (b + 1) * (y ^ (b + 1) * x) := by
              rw [← mul_assoc, ← pow_succ, pow_succ y b]; simp only [mul_assoc]
  induction a with
  | zero => simp
  | succ a ih =>
    have e2 : x * (ω ^ (a * b) * (y ^ b * x ^ a)) = ω ^ (a * b) * (x * (y ^ b * x ^ a)) := by
      rw [← mul_assoc, hc, mul_assoc]
    calc x ^ (a + 1) * y ^ b = x * (x ^ a * y ^ b) := by rw [pow_succ', mul_assoc]
      _ = x * (ω ^ (a * b) * (y ^ b * x ^ a)) := by rw [ih]
      _ = ω ^ (a * b) * (x * (y ^ b * x ^ a)) := e2
      _ = ω ^ (a * b) * ((x * y ^ b) * x ^ a) := by simp only [mul_assoc]
      _ = ω ^ (a * b) * ((ω ^ b * (y ^ b * x)) * x ^ a) := by rw [step1 b]
      _ = ω ^ (a * b) * (ω ^ b * (y ^ b * (x * x ^ a))) := by simp only [mul_assoc]
      _ = ω ^ ((a + 1) * b) * (y ^ b * x ^ (a + 1)) := by
            rw [← mul_assoc, ← pow_add, add_mul, one_mul, pow_succ' x a]

theorem s16c167_frame_mem_centerF {X : Subgroup G} {z : G} :
    z ∈ (Subgroup.center X).map X.subtype ↔ z ∈ X ∧ ∀ y ∈ X, z * y = y * z := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, fun y hy => congrArg Subtype.val (Subgroup.mem_center_iff.1 hw ⟨y, hy⟩).symm⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, Subgroup.mem_center_iff.2 fun y => Subtype.ext (h y y.2).symm, rfl⟩

end

section

variable {G : Type*} {H : Type*} [Group G] [Group H]

theorem symm_mem_center_of_mulEquiv (e : G ≃* H) {w : H} (hw : w ∈ Subgroup.center H) :
    e.symm w ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hw ⊢
  intro y
  apply e.injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, hw]

end

section

variable {G : Type} [Group G]

theorem conj_mem_center_map {P : Subgroup G} {y : G} (hy : y ∈ Subgroup.normalizer (P : Set G))
    {x : G} (hx : x ∈ (Subgroup.center ↥P).map P.subtype) :
    y * x * y⁻¹ ∈ (Subgroup.center ↥P).map P.subtype := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hyP : y * (z : G) * y⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.1 hy _).1 z.2
  refine ⟨⟨y * (z : G) * y⁻¹, hyP⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  intro w
  apply Subtype.ext
  have hw' : y⁻¹ * (w : G) * y ∈ P := by
    have := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (P : Set G)).inv_mem hy)
      (w : G)).1 w.2
    simpa [mul_assoc] using this
  have hzw := Subgroup.mem_center_iff.1 hz ⟨y⁻¹ * (w : G) * y, hw'⟩
  have h1 : y⁻¹ * (w : G) * y * (z : G) = (z : G) * (y⁻¹ * (w : G) * y) :=
    congrArg Subtype.val hzw
  show (w : G) * (y * (z : G) * y⁻¹) = y * (z : G) * y⁻¹ * (w : G)
  calc (w : G) * (y * (z : G) * y⁻¹) = y * (y⁻¹ * (w : G) * y * (z : G)) * y⁻¹ := by group
    _ = y * ((z : G) * (y⁻¹ * (w : G) * y)) * y⁻¹ := by rw [h1]
    _ = y * (z : G) * y⁻¹ * (w : G) := by group

theorem eq_one_of_forall_conj_eq {X : Subgroup G} (hZ : Subgroup.center X = ⊥) {w : G}
    (hw : w ∈ X) (h : ∀ l ∈ X, w * l * w⁻¹ = l) : w = 1 := by
  have hc : (⟨w, hw⟩ : X) ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    change (g : G) * w = w * g
    have := h g g.2
    calc (g : G) * w = w * g * w⁻¹ * w := by rw [this]
      _ = w * g := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact congrArg Subtype.val hc

theorem mem_center_of_forall {L : Subgroup G} {l : G} (hl : l ∈ L)
    (h : ∀ x ∈ L, l * x * l⁻¹ = x) : (⟨l, hl⟩ : L) ∈ Subgroup.center L := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply Subtype.ext
  change (x : G) * l = l * x
  have h1 := h x x.2
  calc (x : G) * l = l * x * l⁻¹ * l := by rw [h1]
    _ = l * x := by group

end

section

variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

omit [Finite GroupType] in
theorem subgroup_normal_of_central (subgroup : Subgroup GroupType)
    (central : subgroup ≤ Subgroup.center GroupType) : subgroup.Normal := by
  refine ⟨?_⟩
  intro element member conjugator
  rw [Subgroup.mem_center_iff.mp (central member) conjugator, mul_assoc, mul_inv_cancel, mul_one]
  exact member

end

section

variable {J : Type} [Group J]

theorem normal_of_le_center' {N : Subgroup J} (hN : N ≤ Subgroup.center J) : N.Normal :=
  ⟨fun n hn g => by rw [(Subgroup.mem_center_iff.mp (hN hn) g), mul_inv_cancel_right]; exact hn⟩

end

section

variable {L : Type*} {L' : Type*} [Group L] [Group L']

theorem map_center_subtype_mulEquiv (e : L ≃* L') {P : Subgroup L} {P' : Subgroup L'}
    (hP : P.map e.toMonoidHom = P') :
    ((Subgroup.center ↥P).map P.subtype).map e.toMonoidHom =
      (Subgroup.center ↥P').map P'.subtype := by
  let eP : ↥P ≃* ↥P' := (e.subgroupMap P).trans (MulEquiv.subgroupCongr hP)
  have hcomp : e.toMonoidHom.comp P.subtype = P'.subtype.comp eP.toMonoidHom := by
    ext x
    rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
  congr 1
  exact Subgroup.map_center_eq eP

end

section

variable {M : Type*} {N : Type*} [Group M] [Group N] {f : M →* N}

theorem map_center_map_subtype (hf : Function.Injective f) (X : Subgroup M) :
    ((Subgroup.center X).map X.subtype).map f =
      (Subgroup.center (X.map f)).map (X.map f).subtype := by
  let e : X ≃* X.map f := X.equivMapOfInjective f hf
  have hcomp : f.comp X.subtype = (X.map f).subtype.comp e.toMonoidHom := by
    ext x
    rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, ← Subgroup.map_center_eq e]
  rfl

end

section

variable {Q : Type} [Group Q]

theorem conj_eq_one_of_mem_center {z : Q} (hz : z ∈ Subgroup.center Q) : MulAut.conj z = 1 := by
  ext x
  rw [MulAut.conj_apply, MulAut.one_apply, ← Subgroup.mem_center_iff.mp hz x,
    mul_inv_cancel_right]

end

section

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem conj_of_central {z : X} (hz : z ∈ Subgroup.center X) (g : X) : g * z * g⁻¹ = z := by
  rw [Subgroup.mem_center_iff.1 hz g, mul_inv_cancel_right]

end

section

variable {Y : Type} [Group Y]

theorem hdRo7CLCoordAux_ker_conj_eq_center (A : Subgroup Y) :
    (MulAut.conj : ↥A →* MulAut ↥A).ker = Subgroup.center ↥A := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h g
    have := DFunLike.congr_fun h g
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc g * x = x * g * x⁻¹ * x := by rw [this]
      _ = x * g := by group
  · intro h
    refine MulEquiv.ext fun g => ?_
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h g]
    group

end

section

universe v

open Subgroup in
theorem a2l_mem_center_of_equiv {A B : Type} [Group A] [Group B] (φ : A ≃* B) {z : A}
    (hz : z ∈ center A) : φ z ∈ center B := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro g
  obtain ⟨a, rfl⟩ := φ.surjective g
  rw [← map_mul, ← map_mul, hz a]

open scoped commutatorElement in
open Subgroup in
theorem altConjCentral {G : Type} [Group G] {a g : G} (ha : a ∈ center G) :
    a * g * a⁻¹ = g := by
  rw [← Subgroup.mem_center_iff.mp ha g]; group

theorem center_le_ker_of_center_eq_bot {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hcenter : Subgroup.center H = ⊥) :
    Subgroup.center G ≤ f.ker := by
  intro z hz
  rw [MonoidHom.mem_ker]
  have hle : Subgroup.map f (Subgroup.center G) ≤ Subgroup.center H :=
    Subgroup.map_center_le_center (f := f) hf
  have hmem : f z ∈ Subgroup.map f (Subgroup.center G) := ⟨z, hz, rfl⟩
  have : f z ∈ (⊥ : Subgroup H) := by rw [← hcenter]; exact hle hmem
  simpa using this

theorem center_perm_three : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  revert g
  decide

open scoped Pointwise commutatorElement IsMulCommutative in
theorem center_three_mul_rotate {G : Type u} [Group G] {a b c : G}
    (ha : a ∈ Subgroup.center G) (hb : b ∈ Subgroup.center G)
    (hc : c ∈ Subgroup.center G) :
    a * (b * c) = c * (a * b) := by
  let aZ : Subgroup.center G := ⟨a, ha⟩
  let bZ : Subgroup.center G := ⟨b, hb⟩
  let cZ : Subgroup.center G := ⟨c, hc⟩
  have h : aZ * (bZ * cZ) = cZ * (aZ * bZ) := by
    simp [mul_assoc, mul_comm]
  exact congrArg Subtype.val h

theorem center_top_eq_bot {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) :
    Subgroup.center ↥(⊤ : Subgroup G) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro y hy
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  have hy' : (y : G) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨g, Subgroup.mem_top g⟩)
  rw [hZ] at hy'
  simpa using hy'

theorem conj_eq_one_iff_of_center_eq_bot {R : Type} [Group R] (hZ : Subgroup.center R = ⊥) (x : R) :
    MulAut.conj x = 1 ↔ x = 1 := by
  refine ⟨fun hx => ?_, fun hx => by rw [hx, map_one]⟩
  have hmem : x ∈ Subgroup.center R := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : x * g * x⁻¹ = g := by
      simpa [MulAut.conj_apply] using congrArg (fun f : MulAut R => f g) hx
    exact (mul_inv_eq_iff_eq_mul.mp hg).symm
  rw [hZ, Subgroup.mem_bot] at hmem
  exact hmem

theorem conj_mem_centralizer_of_mem_center {H : Type} [Group H] (N : Subgroup H) [N.Normal]
    (hNc : N ≤ Subgroup.center H) {t g k : H} (hg : g * t * g⁻¹ * t⁻¹ ∈ N)
    (hk : k * t = t * k) : g * k * g⁻¹ * t = t * (g * k * g⁻¹) := by
  have hw : g⁻¹ * t * g * t⁻¹ ∈ N := by
    have h1 := N.inv_mem ((inferInstance : N.Normal).conj_mem _ hg g⁻¹)
    convert h1 using 1
    group
  set w := g⁻¹ * t * g * t⁻¹ with hw_def
  have hwc := Subgroup.mem_center_iff.mp (hNc hw)
  have hcomm : k * (g⁻¹ * t * g) = (g⁻¹ * t * g) * k := by
    have e1 : g⁻¹ * t * g = w * t := by rw [hw_def]; group
    rw [e1]
    calc k * (w * t) = (k * w) * t := (mul_assoc _ _ _).symm
      _ = (w * k) * t := by rw [hwc k]
      _ = w * (k * t) := mul_assoc _ _ _
      _ = w * (t * k) := by rw [hk]
      _ = (w * t) * k := (mul_assoc _ _ _).symm
  calc g * k * g⁻¹ * t = g * (k * (g⁻¹ * t * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * t * g) * k) * g⁻¹ := by rw [hcomm]
    _ = t * (g * k * g⁻¹) := by group

open Subgroup in
theorem isConj_mul_center {G : Type} [Group G] {a : G} (ha : a ∈ center G)
    {x y : G} (h : IsConj x y) : IsConj (a * x) (a * y) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  have hga : g * a = a * g := Subgroup.mem_center_iff.mp ha g
  have hfix : g * a * g⁻¹ = a := by rw [hga, mul_assoc, mul_inv_cancel, mul_one]
  calc g * (a * x) * g⁻¹ = (g * a * g⁻¹) * (g * x * g⁻¹) := by group
    _ = a * y := by rw [hfix, hg]

lemma isMulCommutative_of_le_map_center {G : Type} [Group G] {J H : Subgroup G}
    (hleZ : J ≤ (Subgroup.center ↥H).map H.subtype) : IsMulCommutative ↥J := by
  refine IsMulCommutative.of_comm fun a b => Subtype.ext ?_
  have hcomm := mul_comm' (⟨(a : G), hleZ a.2⟩ : ↥((Subgroup.center ↥H).map H.subtype))
    ⟨(b : G), hleZ b.2⟩
  simpa using congrArg Subtype.val hcomm

lemma ker_conj_comp_le_center {K G : Type*} [Group K] [Group G]
    (ψ : K →* G) (hker : ψ.ker ≤ Subgroup.center K) (u : K) :
    (ψ.comp (MulAut.conj u).toMonoidHom).ker ≤ Subgroup.center K := by
  intro y hy
  have hy1 : ψ ((MulAut.conj u) y) = 1 := MonoidHom.mem_ker.mp hy
  have hy' : u * y * u⁻¹ ∈ Subgroup.center K := by
    apply hker
    rw [MonoidHom.mem_ker]
    rw [MulAut.conj_apply] at hy1
    exact hy1
  rw [Subgroup.mem_center_iff] at hy' ⊢
  intro z
  have hcy : y = u⁻¹ * (u * y * u⁻¹) * u := by group
  rw [hcy]
  have hcu : u⁻¹ * (u * y * u⁻¹) * u = u * y * u⁻¹ := by
    rw [mul_assoc, ← hy' u, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hcu]
  exact hy' z

theorem ker_id_le_center (G : Type*) [Group G] :
    (MonoidHom.id G).ker ≤ Subgroup.center G := fun x hx => by
  rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hx
  rw [hx]
  exact Subgroup.one_mem _

theorem ker_le_center_comp_mulEquiv_s6chn {H X P : Type*} [Group H] [Group X] [Group P]
    (e : H ≃* X) {φ : X →* P} (hφ : φ.ker ≤ Subgroup.center X) :
    (φ.comp e.toMonoidHom).ker ≤ Subgroup.center H := by
  intro z hz
  have hzc : e z ∈ Subgroup.center X := hφ hz
  rw [Subgroup.mem_center_iff] at hzc ⊢
  intro y
  apply e.injective
  rw [map_mul, map_mul]
  exact hzc (e y)

theorem ker_mulEquiv_le_center {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    e.toMonoidHom.ker ≤ Subgroup.center A := by
  rw [(MonoidHom.ker_eq_bot_iff _).2 e.injective]
  exact bot_le

theorem lfc_ker_comp_conj {K G : Type*} [Group K] [Group G] {ψ : K →* G}
    (hker : ψ.ker ≤ Subgroup.center K) (u : K) :
    (ψ.comp (MulAut.conj u).toMonoidHom).ker ≤ Subgroup.center K := by
  intro z hz
  have hc := hker (show ψ (u * z * u⁻¹) = 1 from hz)
  have hmem := Subgroup.Normal.conj_mem (u * z * u⁻¹) hc u⁻¹
  simpa [mul_assoc] using hmem

theorem lieSEightSp_exists_cover_of_range {G T : Type*} [Group G] [Group T] (π : G →* T)
    (hker : π.ker ≤ Subgroup.center G) {X : Type*} [Group X] (ψ : X →* G)
    (hψ : Function.Injective ψ) {H : Subgroup G} (hH : ψ.range = H) :
    ∃ f : X →* ↥(H.map π), Function.Surjective f ∧ f.ker ≤ Subgroup.center X := by
  subst hH
  refine ⟨(π.subgroupMap ψ.range).comp ψ.rangeRestrict,
    (MonoidHom.subgroupMap_surjective _ _).comp ψ.rangeRestrict_surjective, fun x hx => ?_⟩
  have h1 : π (ψ x) = 1 := congrArg Subtype.val hx
  have h2 : ψ x ∈ Subgroup.center G := hker h1
  rw [Subgroup.mem_center_iff]
  intro y
  apply hψ
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.1 h2 (ψ y)

open scoped Pointwise commutatorElement in
/-- The image of the center under a group isomorphism is the center. -/
lemma map_center_eq_center_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact (Subgroup.centerCongr e ⟨y, hy⟩).2
  · intro x hx
    refine ⟨e.symm x, ?_, ?_⟩
    · exact ((Subgroup.centerCongr e).symm ⟨x, hx⟩).2
    · exact e.apply_symm_apply x

theorem map_center_map_mulEquiv {E E' : Type} [Group E] [Group E'] (θ : E ≃* E')
    (Q : Subgroup E) :
    (Subgroup.center ↥(Q.map θ.toMonoidHom)).map (Q.map θ.toMonoidHom).subtype =
      ((Subgroup.center ↥Q).map Q.subtype).map θ.toMonoidHom := by
  let eQ : ↥Q ≃* ↥(Q.map θ.toMonoidHom) :=
    Q.equivMapOfInjective θ.toMonoidHom θ.injective
  have hfg : (Q.map θ.toMonoidHom).subtype.comp eQ.toMonoidHom =
      θ.toMonoidHom.comp Q.subtype := by
    ext x
    exact Subgroup.coe_equivMapOfInjective_apply Q θ.toMonoidHom θ.injective x
  have hcenter : (Subgroup.center ↥Q).map eQ.toMonoidHom =
      Subgroup.center ↥(Q.map θ.toMonoidHom) := Subgroup.map_center_eq eQ
  calc
    (Subgroup.center ↥(Q.map θ.toMonoidHom)).map (Q.map θ.toMonoidHom).subtype
        = ((Subgroup.center ↥Q).map eQ.toMonoidHom).map
            (Q.map θ.toMonoidHom).subtype := by
          rw [hcenter]
    _ = (Subgroup.center ↥Q).map ((Q.map θ.toMonoidHom).subtype.comp eQ.toMonoidHom) := by
          rw [Subgroup.map_map]
    _ = (Subgroup.center ↥Q).map (θ.toMonoidHom.comp Q.subtype) := by rw [hfg]
    _ = ((Subgroup.center ↥Q).map Q.subtype).map θ.toMonoidHom := by
          rw [← Subgroup.map_map]

theorem mem_center_conj_iff {G : Type*} [Group G] (P g : G) :
    P * g * P⁻¹ ∈ Subgroup.center G ↔ g ∈ Subgroup.center G := by
  constructor
  · intro h
    have := (Subgroup.center G).normal_of_characteristic.conj_mem _ h P⁻¹
    rwa [show P⁻¹ * (P * g * P⁻¹) * P⁻¹⁻¹ = g by group] at this
  · intro h
    exact (Subgroup.center G).normal_of_characteristic.conj_mem _ h P

open scoped commutatorElement in
open Subgroup in
theorem mem_center_of_commute_gen {G : Type*} [Group G] {S : Set G} (hS : closure S = ⊤)
    {u : G} (hu : ∀ s ∈ S, Commute u s) : u ∈ center G := by
  rw [mem_center_iff]
  intro g
  have hg : g ∈ closure S := hS ▸ mem_top g
  induction hg using closure_induction with
  | mem s hs => exact (hu s hs).symm.eq
  | one => rw [one_mul, mul_one]
  | mul x y _ _ hx hy => exact ((Commute.mul_left (a := x) (b := y) (c := u) hx hy))
  | inv x _ hx => exact (Commute.inv_left (a := x) (b := u) hx).eq

open Subgroup in
theorem mem_center_symm {A B : Type} [Group A] [Group B] (φ : A ≃* B) {z : B}
    (hz : z ∈ center B) : φ.symm z ∈ center A := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro g
  apply φ.injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  exact hz (φ g)

theorem mkr_commutatorElement_central {L : Type} [Group L] {z : L}
    (hz : z ∈ Subgroup.center L) (x y : L) :
    (x * z) * y * (x * z)⁻¹ * y⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  let : Bracket L L := commutatorElement
  show ⁅x * z, y⁆ = ⁅x, y⁆
  rw [commutatorElement_mul_left_eq_conj_mul]
  have hz1 : ⁅z, y⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hz y).symm
  rw [hz1, mul_one]
  group

theorem mkr_commutatorElement_central_right {L : Type} [Group L] {z : L}
    (hz : z ∈ Subgroup.center L) (x y : L) :
    x * (y * z) * x⁻¹ * (y * z)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  let : Bracket L L := commutatorElement
  show ⁅x, y * z⁆ = ⁅x, y⁆
  rw [commutatorElement_mul_right_eq_mul_conj]
  have hz1 : ⁅x, z⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hz x
  rw [hz1, mul_one]
  group

theorem mulAut_mul_inv_mul_eq {G : Type*} [Group G] (σ : MulAut G) {a b : G}
    (hb : σ b * b⁻¹ ∈ Subgroup.center G) :
    σ (a * b) * (a * b)⁻¹ = (σ a * a⁻¹) * (σ b * b⁻¹) := by
  have hc : ∀ g : G, g * (σ b * b⁻¹) = (σ b * b⁻¹) * g :=
    fun g => Subgroup.mem_center_iff.mp hb g
  rw [map_mul, mul_inv_rev]
  calc (σ a * σ b) * (b⁻¹ * a⁻¹)
      = σ a * (σ b * b⁻¹) * a⁻¹ := by group
    _ = σ a * ((σ b * b⁻¹) * a⁻¹) := by rw [mul_assoc]
    _ = σ a * (a⁻¹ * (σ b * b⁻¹)) := by rw [← hc a⁻¹]
    _ = (σ a * a⁻¹) * (σ b * b⁻¹) := by rw [mul_assoc]

theorem mul_apply_apply_eq_one {X : Type*} [Group X] (hZ : Subgroup.center X = ⊥)
    {F α : MulAut X} (g : X) (hα : ∀ x, α x = g * F x * g⁻¹) (hF3 : F ^ 3 = 1)
    (hα3 : α ^ 3 = 1) : g * F g * F (F g) = 1 := by
  have hF3' : ∀ x, F (F (F x)) = x := fun x => by
    have := congrArg (fun f : MulAut X => f x) hF3
    simpa [pow_succ] using this
  have hα3' : ∀ x, α (α (α x)) = x := fun x => by
    have := congrArg (fun f : MulAut X => f x) hα3
    simpa [pow_succ] using this
  have key : ∀ x, α (α (α x)) = (g * F g * F (F g)) * x * (g * F g * F (F g))⁻¹ := by
    intro x
    simp only [hα, map_mul, map_inv, hF3']
    group
  have hN : g * F g * F (F g) ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := key x
    rw [hα3' x] at h1
    calc x * (g * F g * F (F g)) = (g * F g * F (F g)) * x * (g * F g * F (F g))⁻¹ *
          (g * F g * F (F g)) := by rw [← h1]
      _ = (g * F g * F (F g)) * x := by group
  rw [hZ] at hN
  exact Subgroup.mem_bot.mp hN

theorem mul_comm_of_mem_kernel {G : Type} [Group G] {Z : Subgroup G}
    (hZc : Z ≤ Subgroup.center G) {p d : ℕ} (hcop : Nat.Coprime p d)
    (hZd : ∀ z ∈ Z, z ^ d = 1) {a g : G} (ha : a ^ p = 1)
    (hmem : g * a * g⁻¹ * a⁻¹ ∈ Z) : g * a = a * g := by
  have hc : Commute (g * a * g⁻¹ * a⁻¹) a :=
    (Subgroup.mem_center_iff.mp (hZc hmem) a).symm
  have hzp : (g * a * g⁻¹ * a⁻¹) ^ p = 1 := by
    have h1 : (g * a * g⁻¹) ^ p = 1 := by rw [conj_pow, ha]; simp
    have h2 : g * a * g⁻¹ = (g * a * g⁻¹ * a⁻¹) * a := by group
    rw [h2, Commute.mul_pow hc, ha, mul_one] at h1
    exact h1
  have hz1 : g * a * g⁻¹ * a⁻¹ = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
      (orderOf_dvd_iff_pow_eq_one.mpr hzp)
      (orderOf_dvd_iff_pow_eq_one.mpr (hZd _ hmem)))
  have hconj : g * a * g⁻¹ = a := by
    rw [show g * a * g⁻¹ = (g * a * g⁻¹ * a⁻¹) * a by group, hz1, one_mul]
  calc g * a = g * a * g⁻¹ * g := by group
    _ = a * g := by rw [hconj]

open Subgroup in
theorem mul_self_central_mul {G : Type*} [Group G] {c x : G} (hc : c ∈ center G)
    (hc2 : c * c = 1) (hx2 : x * x = 1) : c * x * (c * x) = 1 := by
  calc c * x * (c * x) = c * (x * c) * x := by group
    _ = c * (c * x) * x := by rw [mem_center_iff.mp hc x]
    _ = (c * c) * (x * x) := by group
    _ = 1 := by rw [hc2, hx2, one_mul]

theorem pinned_center_of_inj {K G : Type*} [Group K] [Group G]
    (ι : K →* G) (hι : Function.Injective ι) {y : K}
    (hy : ι y ∈ Subgroup.center G) : y ∈ Subgroup.center K := by
  rw [Subgroup.mem_center_iff] at hy ⊢
  intro z
  apply hι
  rw [map_mul, map_mul]
  exact hy (ι z)

theorem rckXF_conj_pow_apply {G : Type*} [Group G] {k y z : G}
    (hz : z ∈ Subgroup.center G) (h : k * y * k⁻¹ = z * y) (n : ℕ) :
    ((MulAut.conj k) ^ n) y = z ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul]
    have hzpow : (MulAut.conj k) (z ^ n) = z ^ n := by
      rw [MulAut.conj_apply]
      have hzc : z ^ n ∈ Subgroup.center G := pow_mem hz n
      have hcomm := Subgroup.mem_center_iff.mp hzc k
      rw [hcomm]; group
    rw [hzpow, MulAut.conj_apply, h, pow_succ]
    group

theorem res1340_inf_eq_bot_of_center_eq_bot {S : Type*} [Group S] {A B : Subgroup S}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) (hA : Subgroup.center ↥A = ⊥) : A ⊓ B = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxA, hxB⟩
  have hx : (⟨x, hxA⟩ : ↥A) ∈ Subgroup.center ↥A :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (hAB g g.2 x hxB)
  rw [hA, Subgroup.mem_bot] at hx
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx)

open Subgroup in
theorem sec63PT_subgroupMap_ker_le_center {A P : Type} [Group A] [Group P] (ρ : A →* P)
    (hker : ρ.ker ≤ center A) (H : Subgroup A) :
    (ρ.subgroupMap H).ker ≤ center ↥H := by
  intro v hv
  rw [Subgroup.mem_center_iff]
  intro g
  have hv1 : ρ (v : A) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hv)
  exact Subtype.ext (Subgroup.mem_center_iff.mp (hker (MonoidHom.mem_ker.mpr hv1)) (g : A))

theorem uc22s206q_conj_mul {G : Type*} [Group G] {B : G} (hB : B ∈ Subgroup.center G)
    (y c : G) : y * (B * c) * y⁻¹ = B * (y * c * y⁻¹) := by
  calc y * (B * c) * y⁻¹ = (y * B) * c * y⁻¹ := by group
    _ = (B * y) * c * y⁻¹ := by rw [Subgroup.mem_center_iff.1 hB y]
    _ = B * (y * c * y⁻¹) := by group

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
theorem mem_map_center_iff_ch615 {K : Subgroup G} {x : G} :
    x ∈ (center K).map K.subtype ↔ x ∈ K ∧ ∀ k ∈ K, x * k = k * x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, fun k hk => congrArg Subtype.val (mem_center_iff.1 hz ⟨k, hk⟩).symm⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨x, hx⟩, mem_center_iff.2 fun k => Subtype.ext (hc k k.2).symm, rfl⟩

end

section

open Subgroup
variable {K : Type*} [Group K]

theorem isMulCommutative_of_le_center {N : Subgroup K} (hN : N ≤ center K) :
    IsMulCommutative ↥N := ⟨⟨fun a b => Subtype.ext (mem_center_iff.1 (hN b.2) a)⟩⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_mem_center_map_of_mem_normalizer {R : Subgroup G} {a z : G}
    (han : a ∈ Subgroup.normalizer (R : Set G))
    (hz : z ∈ (Subgroup.center ↥R).map R.subtype) :
    a * z * a⁻¹ ∈ (Subgroup.center ↥R).map R.subtype := by
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hz
  have hazR : a * (c : G) * a⁻¹ ∈ R :=
    (Subgroup.mem_normalizer_iff.mp han (c : G)).1 c.2
  refine Subgroup.mem_map.mpr ⟨⟨a * (c : G) * a⁻¹, hazR⟩, ?_, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro s
  apply Subtype.ext
  have h1 : a⁻¹ * (s : G) * a ∈ R := by
    have h := (Subgroup.mem_normalizer_iff.mp
      ((Subgroup.normalizer (R : Set G)).inv_mem han) (s : G)).1 s.2
    simpa using h
  have h2 : (a⁻¹ * (s : G) * a) * (c : G) = (c : G) * (a⁻¹ * (s : G) * a) := by
    have h := congrArg Subtype.val
      (Subgroup.mem_center_iff.mp hc ⟨a⁻¹ * (s : G) * a, h1⟩)
    simpa using h
  show (s : G) * (a * (c : G) * a⁻¹) = (a * (c : G) * a⁻¹) * (s : G)
  calc (s : G) * (a * (c : G) * a⁻¹)
      = a * ((a⁻¹ * (s : G) * a) * (c : G)) * a⁻¹ := by group
    _ = a * ((c : G) * (a⁻¹ * (s : G) * a)) * a⁻¹ := by rw [h2]
    _ = (a * (c : G) * a⁻¹) * (s : G) := by group

end

section

open scoped commutatorElement IsMulCommutative
variable {E : Type*} [Group E]

theorem theorem_11_7_conj_eq_self_of_mem_center {k z : E} (hz : z ∈ Subgroup.center E) : k * z * k⁻¹ = z := by
  rw [Subgroup.mem_center_iff.mp hz k, mul_inv_cancel_right]

end

section

variable {E : Type u} {F : Type v} [Group E] [Group F]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normalizer_le_normalizer_mapped_center (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) ≤
      Subgroup.normalizer ((Subgroup.center P).map P.subtype : Set G) := by
  intro g hg
  let a : MulAut P := P.normalizerMonoidHom ⟨g, hg⟩
  have h := congrArg (Subgroup.map P.subtype) (Subgroup.map_center_eq a)
  have hcomp : P.subtype.comp a.toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp P.subtype := by
    ext x
    exact Subgroup.normalizerMonoidHom_apply_apply_coe P ⟨g, hg⟩ x
  simp only [Subgroup.map_map] at h
  change (Subgroup.center P).map (P.subtype.comp a.toMonoidHom) =
    (Subgroup.center P).map P.subtype at h
  rw [hcomp, ← Subgroup.map_map] at h
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h

end

section

variable {G : Type} [Group G] [Finite G] {X : Subgroup G}

omit [Finite G] in
theorem commute_of_mem_center_ghc {c : ↥X} (hc : c ∈ Subgroup.center ↥X) {g : G} (hg : g ∈ X) :
    g * c = c * g :=
  congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨g, hg⟩)

end

section

variable {K : Type} [Group K]

theorem eq_of_conj_eq_kz2 (hZ : Subgroup.center K = ⊥) {a b : K}
    (h : ∀ y : K, a * y * a⁻¹ = b * y * b⁻¹) : a = b := by
  have hc : b⁻¹ * a ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro g
    calc g * (b⁻¹ * a) = b⁻¹ * (b * g * b⁻¹) * a := by group
      _ = b⁻¹ * (a * g * a⁻¹) * a := by rw [h g]
      _ = (b⁻¹ * a) * g := by group
  rw [hZ] at hc
  exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hc)).symm

end

section

variable {Y : Type u} [Group Y] [Finite Y]

omit [Finite Y] in
theorem map_center_subgroupOf {D C : Subgroup Y} (hDC : D ≤ C) :
    ((Subgroup.center (D.subgroupOf C)).map (D.subgroupOf C).subtype).map C.subtype =
      (Subgroup.center D).map D.subtype := by
  let f : D.subgroupOf C ≃* D := Subgroup.subgroupOfEquivOfLe hDC
  calc
    ((Subgroup.center (D.subgroupOf C)).map (D.subgroupOf C).subtype).map C.subtype =
        (Subgroup.center (D.subgroupOf C)).map
          (C.subtype.comp (D.subgroupOf C).subtype) := Subgroup.map_map _ _ _
    _ = (Subgroup.center (D.subgroupOf C)).map
        (D.subtype.comp f.toMonoidHom) := rfl
    _ = ((Subgroup.center (D.subgroupOf C)).map f.toMonoidHom).map D.subtype :=
      (Subgroup.map_map _ _ _).symm
    _ = (Subgroup.center D).map D.subtype :=
      congrArg (fun S => S.map D.subtype) (Subgroup.map_center_eq f)

end

end

end CFSG

end

namespace CFSG.OddStandard.SmallF3.HarrisU33.Outside
open Subgroup
variable {S : Type} [Group S] [Finite S]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UCK.UC46.K22p.map_eq_of_pointwise_invariant (ρ : MulAut S) (N : Subgroup S) (hN : ∀ n ∈ N, ρ n ∈ N) :
    N.map ρ.toMonoidHom = N := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro x ⟨n, hn, rfl⟩
    exact hN n hn
  · rw [Subgroup.card_map_of_injective ρ.injective]

end CFSG.OddStandard.SmallF3.HarrisU33.Outside

namespace CFSG.StandardType

public theorem tpq_conj_commute_iff {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥)
    (a : MulAut G) (d : G) : a * MulAut.conj d = MulAut.conj d * a ↔ a d = d := by
  have hconj : a * MulAut.conj d * a⁻¹ = MulAut.conj (a d) := by
    ext x
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
    have hax : a (a⁻¹ x) = x := by simp
    rw [hax]
  constructor
  · intro h
    have h2 : MulAut.conj (a d) = MulAut.conj d := by rw [← hconj, h]; group
    exact conj_injective_of_center_bot hZ h2
  · intro h
    have h2 : MulAut.conj (a d) = MulAut.conj d := by rw [h]
    have h3 : a * MulAut.conj d * a⁻¹ = MulAut.conj d := by rw [hconj, h2]
    calc a * MulAut.conj d = a * MulAut.conj d * a⁻¹ * a := by group
      _ = MulAut.conj d * a := by rw [h3]

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec12.Item125Diag

public theorem mul_inv_mem_center_of_commute {X : Type*} [Group X] {σ : MulAut X} {b : X}
    (h : σ * MulAut.conj b = MulAut.conj b * σ) : σ b * b⁻¹ ∈ Subgroup.center X := by
  have h1 : MulAut.conj (σ b) = MulAut.conj b := by
    ext y
    have h2 := congrArg (fun τ : MulAut X => τ (σ⁻¹ y)) h
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.apply_inv_self, map_mul,
      map_inv] at h2
    rw [MulAut.conj_apply, MulAut.conj_apply, h2]
  refine mem_center_of_conj_eq_one ?_
  rw [map_mul, map_inv, h1, mul_inv_cancel]

end CFSG.RankThree.PartTwo.Sec12.Item125Diag

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
variable {X : Type*} [Group X]

public theorem _root_.CFSG.conj_mem_iSup_c2 {ι : Type*} {A : Subgroup X} (F : ι → Subgroup X)
    (hF : ∀ i, ∀ c ∈ A, ∀ g ∈ F i, c * g * c⁻¹ ∈ F i) :
    ∀ c ∈ A, ∀ g ∈ ⨆ i, F i, c * g * c⁻¹ ∈ ⨆ i, F i := by
  intro c hc g hg
  refine Subgroup.iSup_induction F (C := fun x => c * x * c⁻¹ ∈ ⨆ i, F i) hg
    (fun i x hx => Subgroup.mem_iSup_of_mem i (hF i c hc x hx)) (by simp) fun x y hx hy => ?_
  have e : c * (x * y) * c⁻¹ = (c * x * c⁻¹) * (c * y * c⁻¹) := by group
  rw [e]
  exact Subgroup.mul_mem _ hx hy

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.StandardType.SporadicShape

public theorem lr2optd_card_mulAut_dvd_of_normalForm {S Q : Type} [Group S] [Group Q]
    (hZ : Subgroup.center S = ⊥) (Θ : MulAut S →* Q)
    (hker : Θ.ker = (MulAut.conj : S →* MulAut S).range) :
    Nat.card (MulAut S) ∣ Nat.card Q * Nat.card S := by
  have hinj : Function.Injective (MulAut.conj : S →* MulAut S) := conj_inj_of_center_bot hZ
  have hker_card : Nat.card Θ.ker = Nat.card S := by
    rw [hker]
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have hrange_dvd : Nat.card Θ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card Θ.range
  have hcard : Nat.card (MulAut S) = Nat.card Θ.ker * Nat.card Θ.range := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Θ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange Θ).toEquiv, mul_comm]
  rw [hcard, hker_card, mul_comm (Nat.card S) (Nat.card Θ.range)]
  exact mul_dvd_mul_right hrange_dvd (Nat.card S)

end CFSG.StandardType.SporadicShape

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem orderOf_conj_eq_of_center_eq_bot {Y : Type*} [Group Y]
    (hZ : Subgroup.center Y = ⊥) (y : Y) :
    orderOf (MulAut.conj y) = orderOf y :=
  orderOf_injective _ (conj_injective_of_center_bot hZ) y

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem exists_lift_of_range_le {S B : Type} [Group S] [Group B]
    (hZ : Subgroup.center S = ⊥) (α : B →* MulAut S)
    (hle : α.range ≤ (MulAut.conj : S →* MulAut S).range) :
    ∃ β : B →* S, ∀ b, MulAut.conj (β b) = α b := by
  have hinj := conj_inj_of_center_bot hZ
  refine ⟨(MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
    (α.codRestrict _ fun b => hle ⟨b, rfl⟩), fun b => ?_⟩
  change MulAut.conj ((MonoidHom.ofInjective hinj).symm (α.codRestrict _ _ b)) = α b
  rw [MonoidHom.apply_ofInjective_symm]
  rfl

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThree.PartTwo.Sec4.Res417Three

public theorem le_center_of_map_conj_eq_bot {X : Type*} [Group X] {T : Subgroup X}
    (h : T.map (MulAut.conj : X →* MulAut X) = ⊥) : T ≤ Subgroup.center X := by
  intro t ht
  rw [← conj_ker_eq_center, MonoidHom.mem_ker]
  have : MulAut.conj t ∈ T.map (MulAut.conj : X →* MulAut X) := ⟨t, ht, rfl⟩
  rw [h, Subgroup.mem_bot] at this
  exact this

end CFSG.RankThree.PartTwo.Sec4.Res417Three

namespace CFSG.HardMathSupport.Dickson.Sec6.OrthBlocks
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem commute_of_mem_iSup {ι : Type*} (a b : ι → Subgroup G)
    (h : ∀ i j, ∀ x ∈ a i, ∀ y ∈ b j, Commute x y) :
    ∀ x ∈ ⨆ i, a i, ∀ y ∈ ⨆ j, b j, Commute x y := by
  intro x hx y hy
  refine Subgroup.iSup_induction a (C := fun x => Commute x y) hx
    (fun i x hxi => ?_) (Commute.one_left _) fun x₁ x₂ h₁ h₂ => h₁.mul_left h₂
  exact Subgroup.iSup_induction b (C := fun y => Commute x y) hy
    (fun j y hyj => h i j x hxi y hyj) (Commute.one_right _) fun y₁ y₂ h₁ h₂ => h₁.mul_right h₂

end CFSG.HardMathSupport.Dickson.Sec6.OrthBlocks

namespace CFSG.ComponentClassification.LiteratureLocal
variable {G : Type*} [Group G]

public theorem zpowers_inf_eq_bot_of_not_mem {x : G} (hx : orderOf x = 2) {L : Subgroup G}
    (hxL : x ∉ L) : Subgroup.zpowers x ⊓ L = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz, hzL⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rw [Subgroup.mem_bot]
  have hx2 : x ^ (2 : ℤ) = 1 := by
    have h := pow_orderOf_eq_one x
    rw [hx] at h
    exact_mod_cast h
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, zpow_mul, hx2, one_zpow]
  · exfalso
    rw [zpow_add, zpow_mul, hx2, one_zpow, one_mul, zpow_one] at hzL
    exact hxL hzL

end CFSG.ComponentClassification.LiteratureLocal

namespace CFSG.RankThree.PartTwo.Sec20

public theorem mul_comm_of_conj_comm {P : Type*} [Group P] (hZ : Subgroup.center P = ⊥)
    {g v : P} (h : MulAut.conj g * MulAut.conj v = MulAut.conj v * MulAut.conj g) :
    g * v = v * g := by
  have h1 : MulAut.conj ((v * g)⁻¹ * (g * v)) = 1 := by
    simp only [map_mul, map_inv]
    rw [h, inv_mul_cancel]
  exact (inv_mul_eq_one.mp (eq_one_of_conj_eq_one hZ h1)).symm

end CFSG.RankThree.PartTwo.Sec20

namespace CFSG.RankThree.PartTwo.Sec4.Proof430

public theorem center_eq_bot_of_equiv {X Y : Type*} [Group X] [Group Y]
    (h : Subgroup.center Y = ⊥) (e : X ≃* Y) : Subgroup.center X = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hez : e z ∈ Subgroup.center Y := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hz x]
  rw [h, Subgroup.mem_bot] at hez
  exact Subgroup.mem_bot.mpr (e.injective (by rw [hez, map_one]))

end CFSG.RankThree.PartTwo.Sec4.Proof430

namespace CFSG.EvenSporadicStandard.Induction.Junction
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem subgroupOf_iSup {C : Subgroup G} {ι : Type*} {A : ι → Subgroup G} (hAC : ∀ i, A i ≤ C) :
    (⨆ i, A i).subgroupOf C = ⨆ i, (A i).subgroupOf C := by
  apply Subgroup.map_injective C.subtype_injective
  rw [Subgroup.map_iSup, map_subgroupOf_eq_of_le (iSup_le hAC)]
  exact (iSup_congr fun i => (map_subgroupOf_eq_of_le (hAC i)).symm)

end CFSG.EvenSporadicStandard.Induction.Junction
