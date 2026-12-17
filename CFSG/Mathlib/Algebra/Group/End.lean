module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.CompletePartialOrder
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Grind.Lemmas
public import Init.Grind.Util
public import Init.PropLemmas
public import Init.SimpLemmas
import CFSG.Shared.Mathlib.Algebra.Group.End

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.End`

Lemmas about notions from `Mathlib.Algebra.Group.End` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Equiv in
theorem a6aut_perm_pow_four (g : Perm (Fin 6)) (h : g ^ 8 = 1) : g ^ 4 = 1 := by
  have hdvd : orderOf g ∣ 8 := orderOf_dvd_of_pow_eq_one h
  have hcycles : ∀ n ∈ g.cycleType, n ∣ 4 := by
    intro n hn
    have hbound : n ≤ 6 := (Multiset.le_sum_of_mem hn).trans (by simpa using g.sum_cycleType_le)
    have hn8 : n ∣ 8 := by
      have h1 := Multiset.dvd_lcm hn
      rw [g.lcm_cycleType] at h1
      exact h1.trans hdvd
    have hn2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
    interval_cases n <;> omega
  have h4 : orderOf g ∣ 4 := by
    rw [← g.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr hcycles
  exact orderOf_dvd_iff_pow_eq_one.1 h4

theorem ae8k_inv_apply (σ : Equiv.Perm (Fin 8)) (x : Fin 8) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem allInner_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∀ φ : MulAut Y, ∃ g, φ = MulAut.conj g) (φ : MulAut X) : ∃ g, φ = MulAut.conj g := by
  obtain ⟨g, hg⟩ := h (MulAut.congr e φ)
  refine ⟨e.symm g, MulEquiv.ext fun x => ?_⟩
  have h1 := congrArg (fun ψ : MulAut Y => ψ (e x)) hg
  apply e.injective
  simpa [MulAut.congr_apply] using h1

theorem alpha_three_apply {G : Type*} [Group G] (θ : MulAut G) (h : θ ^ 3 = 1) (A : G) :
    θ (θ (θ A)) = A := by
  have := congrArg (fun f : MulAut G => f A) h
  simpa [pow_succ, MulAut.mul_apply] using this

theorem ap_inv (σ : Equiv.Perm (Fin 2300)) (x : Fin 2300) : σ (σ⁻¹ x) = x := by simp

theorem apply_eq_of_comm_conj {C : Type*} [Group C]
    (hinj : Function.Injective (MulAut.conj : C →* MulAut C)) (η : MulAut C) (x : C)
    (h : η * (MulAut.conj x : MulAut C) = (MulAut.conj x : MulAut C) * η) : η x = x := by
  apply hinj
  refine MulEquiv.ext fun y => ?_
  have h1 := congrArg (fun φ : MulAut C => φ (η.symm y)) h
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
    MulEquiv.apply_symm_apply] at h1
  simpa [MulAut.conj_apply] using h1

theorem apply_zpow_eq_of_apply_eq {G : Type*} [Group G] (f : MulAut G) {z : G} (h : f z = z)
    (s : ℤ) : (f ^ s) z = z := by
  have hz : f ∈ MulAction.stabilizer (MulAut G) z := by
    rw [MulAction.mem_stabilizer_iff]
    exact h
  exact (MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ hz s))

theorem aut_apply_inv {V : Type*} [CommGroup V] (g : MulAut V) (x : V) : g (g⁻¹ x) = x :=
  MulAut.apply_inv_self V g x

theorem aut_cube_apply {H : Type} [Group H] {β : MulAut H} (h3 : β ^ 3 = 1) (h : H) :
    β (β (β h)) = h := by
  have := congrArg (fun f : MulAut H => f h) h3
  simpa [pow_succ] using this

theorem aut_eq_conj_symm_of_congr {S Y : Type*} [Group S] [Group Y] (e : S ≃* Y) (α : MulAut S)
    (y : Y) (h : MulAut.congr e α = MulAut.conj y) : α = MulAut.conj (e.symm y) := by
  apply (MulAut.congr e).injective
  rw [h]
  ext z
  simp [MulAut.congr_apply, map_mul, map_inv]

theorem aut_mul_mul_inv {V : Type*} [CommGroup V] (g : MulAut V) (a b : V) :
    g (a * b) * (a * b)⁻¹ = (g a * a⁻¹) * (g b * b⁻¹) := by
  rw [map_mul, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

theorem burnsideA315y_perm4_conj_inv : ∀ σ : Equiv.Perm (Fin 4), σ ^ 3 = 1 →
    ∃ τ : Equiv.Perm (Fin 4), τ * σ * τ⁻¹ = σ⁻¹ := by
  decide +kernel

open Equiv Equiv.Perm in
theorem cbz_comm_swap {m : ℕ} {i j : Fin m} {x : Perm (Fin m)} (hi : x i = i) (hj : x j = j) :
    x * swap i j = swap i j * x := by
  rw [mul_swap_eq_swap_mul, hi, hj]

open Equiv in
theorem center_gens : ∀ σ : Perm (Fin 6), σ * (swap 0 1 * swap 1 2) = (swap 0 1 * swap 1 2) * σ →
    σ * (swap 1 2 * swap 2 3) = (swap 1 2 * swap 2 3) * σ →
    σ * (swap 2 3 * swap 3 4) = (swap 2 3 * swap 3 4) * σ →
    σ * (swap 3 4 * swap 4 5) = (swap 3 4 * swap 4 5) * σ → σ = 1 := by
  decide +kernel

theorem center_perm_four : ∀ σ : Equiv.Perm (Fin 4),
    (∀ τ : Equiv.Perm (Fin 4), τ * σ = σ * τ) → σ = 1 := by
  decide

theorem ch_mulAut_map_one {V : Type*} [CommGroup V] (g : MulAut V) : g 1 = 1 := map_one g

theorem comm_mul {V : Type} [CommGroup V] (x : MulAut V) (a b : V) :
    x (a * b) * (a * b)⁻¹ = (x a * a⁻¹) * (x b * b⁻¹) := by
  rw [map_mul, mul_inv]
  ac_rfl

theorem comm_of_conj_fix {G : Type*} [Group G] {s q : G} (h : (MulAut.conj s : MulAut G) q = q) :
    s * q = q * s := by
  have := h
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
  exact this

theorem commute_swap_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (Equiv.swap a b) (Equiv.swap c d) := by
  refine Equiv.Perm.Disjoint.commute ?_
  intro z
  by_cases hz : z = a ∨ z = b
  · right
    rcases hz with rfl | rfl
    · exact Equiv.swap_apply_of_ne_of_ne hac had
    · exact Equiv.swap_apply_of_ne_of_ne hbc hbd
  · left
    push Not at hz
    exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2

open scoped commutatorElement in
open Equiv in
open Equiv.Perm in
theorem commute_swap_of_fix {a b : Fin 8} (w : Perm (Fin 8)) (hwa : w a = a) (hwb : w b = b) :
    w * swap a b = swap a b * w := by
  ext x
  simp only [Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [swap_apply_left, hwa, swap_apply_left, hwb]
  · by_cases hxb : x = b
    · subst hxb
      rw [swap_apply_right, hwb, swap_apply_right, hwa]
    · rw [swap_apply_of_ne_of_ne hxa hxb]
      have hwx : w x ≠ a := fun h => hxa (w.injective (h.trans hwa.symm))
      have hwx' : w x ≠ b := fun h => hxb (w.injective (h.trans hwb.symm))
      rw [swap_apply_of_ne_of_ne hwx hwx']

theorem congr_apply' {G L : Type*} [Group G] [Group L] (e : G ≃* L) (φ : MulAut G) (b : L) :
    MulAut.congr e φ b = e (φ (e.symm b)) := rfl

theorem congr_congr_symm {S M : Type*} [Group S] [Group M] (e : S ≃* M)
    (φ : MulAut M) : MulAut.congr e (MulAut.congr e.symm φ) = φ := by
  ext x
  simp [MulAut.congr_apply]

theorem congr_conj_conj {G : Type*} [Group G] (g z : G) :
    MulAut.congr (MulAut.conj g) (MulAut.conj z) = MulAut.conj (g * z * g⁻¹) := by
  ext x
  show (MulAut.conj g) ((MulAut.conj z) ((MulAut.conj g).symm x)) = _
  rw [MulAut.conj_symm_apply, MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply]
  group

theorem congr_conj_eq {A B : Type*} [Group A] [Group B] (e : A ≃* B) (x : A) :
    MulAut.congr e (MulAut.conj x) = MulAut.conj (e x) :=
  MulEquiv.ext fun y => by simp [MulAut.congr_apply, MulAut.conj_apply]

theorem congr_eq_conj_imp {K C : Type} [Group K] [Group C] (e : K ≃* C) (α : MulAut K) (g : C)
    (h : MulAut.congr e α = MulAut.conj g) : α = MulAut.conj (e.symm g) := by
  refine MulEquiv.ext fun k => ?_
  apply e.injective
  have hk := congrArg (fun φ : MulAut C => φ (e k)) h
  simp only [MulAut.congr_apply, MulAut.conj_apply] at hk
  rw [MulAut.conj_apply, map_mul, map_mul]
  simp only [MulEquiv.apply_symm_apply, map_inv]
  rw [← hk]
  simp

theorem congr_symm_congr {S M : Type*} [Group S] [Group M] (e : S ≃* M)
    (φ : MulAut S) : MulAut.congr e.symm (MulAut.congr e φ) = φ := by
  ext x
  simp [MulAut.congr_apply]

theorem congr_symm_trans_congr {S S' M : Type} [Group S] [Group S'] [Group M] (g : S ≃* S')
    (E : S ≃* M) (φ : MulAut S) :
    MulAut.congr (g.symm.trans E) (MulAut.congr g φ) = MulAut.congr E φ := by
  ext x
  simp [MulAut.congr_apply]

theorem congr_toMonoidHom_apply {G : Type*} [Group G] (ψ β : MulAut G) :
    (MulAut.congr ψ).toMonoidHom β = ψ * β * ψ⁻¹ :=
  MulEquiv.ext fun _ => rfl

theorem congr_trans_apply {A B C : Type*} [Group A] [Group B] [Group C] (e₁ : A ≃* B) (e₂ : B ≃* C)
    (β : MulAut A) : MulAut.congr (e₁.trans e₂) β = MulAut.congr e₂ (MulAut.congr e₁ β) :=
  MulEquiv.ext fun _ => rfl

theorem congr_trans_eq {T A B : Type*} [Group T] [Group A] [Group B] (φ : T ≃* A) (Θ : A ≃* B)
    (f₁ : MulAut T) (a : MulAut A) (b : MulAut B) (ha : MulAut.congr φ f₁ = a)
    (hΘ : ∀ x, Θ (a x) = b (Θ x)) : MulAut.congr (φ.trans Θ) f₁ = b := by
  ext y
  have h1 : MulAut.congr (φ.trans Θ) f₁ y = Θ (a (Θ.symm y)) := by
    rw [← ha, MulAut.congr_apply, MulAut.congr_apply]
    rfl
  rw [h1, hΘ, MulEquiv.apply_symm_apply]

theorem conj_apply_mul {X : Type*} [Group X] (β : MulAut X) (x : X) :
    MulAut.conj (β x) * β = β * MulAut.conj x := by
  ext y
  simp [MulAut.mul_apply, map_mul, map_inv]

theorem conj_conj_self {G : Type*} [Group G] {t : G} (h : t * t = 1) (x : G) :
    MulAut.conj t (MulAut.conj t x) = x := by
  have h1 : t⁻¹ * t⁻¹ = 1 := by rw [← mul_inv_rev, h, inv_one]
  rw [MulAut.conj_apply, MulAut.conj_apply]
  calc t * (t * x * t⁻¹) * t⁻¹ = (t * t) * x * (t⁻¹ * t⁻¹) := by group
    _ = x := by rw [h, h1, one_mul, mul_one]

theorem conj_fixed {G : Type*} [Group G] (h β : MulAut G) {s : G} (hs : β s = s) :
    (h * β * h⁻¹) (h s) = h s := by
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self, hs]

lemma conj_hom {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (r₀ : X) :
    ((MulAut.conj (e r₀)).toMonoidHom).comp e.toMonoidHom =
      e.toMonoidHom.comp ((MulAut.conj r₀).toMonoidHom) := by
  ext a
  simp [map_mul]

theorem conj_hom_apply {G : Type} [Group G] (h x : G) :
    (MulAut.conj h).toMonoidHom x = h * x * h⁻¹ := by
  simp [MulAut.conj_apply]

theorem conj_hom_injective {G : Type*} [Group G] (c : G) :
    Function.Injective (MulAut.conj c).toMonoidHom := fun a b h => by
  simpa using h

theorem conj_injective_of {Y : Type} [Group Y] (hcen : ∀ z : Y, (∀ x, z * x = x * z) → z = 1) :
    Function.Injective (MulAut.conj : Y →* MulAut Y) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro z hz
  rw [MonoidHom.mem_ker] at hz
  rw [Subgroup.mem_bot]
  refine hcen z (fun x => ?_)
  have := DFunLike.congr_fun hz x
  simp only [MulAut.conj_apply, MulAut.one_apply] at this
  exact mul_inv_eq_iff_eq_mul.mp this

theorem conj_injective_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : Function.Injective (MulAut.conj : H →* MulAut H)) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  intro g g' h
  apply e.injective
  apply hH
  ext x
  have := congrArg (fun φ : MulAut G => e (φ (e.symm x))) h
  simpa [MulAut.conj_apply] using this

theorem conj_inv_comp_conj {G : Type} [Group G] (g : G) :
    (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
  ext x
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  group

theorem conj_inv_toMonoidHom_apply {G : Type} [Group G] (k x : G) :
    (MulAut.conj k⁻¹).toMonoidHom x = k⁻¹ * x * k := by
  change MulAut.conj k⁻¹ x = k⁻¹ * x * k
  rw [MulAut.conj_apply]
  simp

theorem conj_mul_mul_conj_inv {P : Type*} [Group P] (α : MulAut P) (g : P) :
    MulAut.conj g * α * (MulAut.conj g)⁻¹ = MulAut.conj (g * (α g)⁻¹) * α := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_inv_apply, MulAut.conj_apply, map_mul, map_inv]

theorem conj_mul_pow_three {G : Type*} [Group G] (g : G) (β : MulAut G) :
    (MulAut.conj g * β) ^ 3 = MulAut.conj (g * β g * β (β g)) * β ^ 3 := by
  ext x
  rw [pow_three, pow_three]
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

open Equiv in
theorem conj_mul_swap (σ : Perm (Fin 7)) (a b c d : Fin 7) :
    σ * (swap a b * swap c d) * σ⁻¹ = swap (σ a) (σ b) * swap (σ c) (σ d) := by
  have hsw : ∀ a b : Fin 7, σ * swap a b * σ⁻¹ = swap (σ a) (σ b) := fun a b => by
    rw [Equiv.swap_apply_apply]
  rw [← hsw, ← hsw]
  group

theorem conj_mul_toMonoidHom {G : Type*} [Group G] (a b : G) :
    (MulAut.conj (a * b)).toMonoidHom =
      (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom := by
  ext x
  simp [mul_assoc]

theorem conj_pow_apply {T S : Type} [Group T] [Group S] (e : T ≃* S) (α : MulAut T) (n : ℕ) (x : S) :
    ((e.symm.trans (α.trans e)) ^ n) x = e ((α ^ n) (e.symm x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih, pow_succ, MulAut.mul_apply]
    congr 1
    simp

theorem conj_twist {Y : Type} [Group Y] (α : MulAut Y) (y g : Y) :
    MulAut.conj y * (MulAut.conj g * α) * (MulAut.conj y)⁻¹ =
      MulAut.conj (y * g * (α y)⁻¹) * α := by
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, mul_assoc]

theorem conjugation_product {G : Type*} [Group G] (a b x : G) :
    MulAut.conj (a * b) x = MulAut.conj a (MulAut.conj b x) := by
  simp only [MulAut.conj_apply]
  group

theorem eq_conj_of_congr_eq_conj {R R' : Type} [Group R] [Group R'] (e : R ≃* R')
    {φ : MulAut R} {x : R'} (h : MulAut.congr e φ = MulAut.conj x) :
    φ = MulAut.conj (e.symm x) := by
  ext y
  have h1 := congrArg (fun ψ : MulAut R' => ψ (e y)) h
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulAut.conj_apply] at h1
  apply e.injective
  rw [h1, MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

theorem eq_one_of_central_mulAut {S : Type*} [Group S] (hS : ∀ s : S, (∀ t, s * t = t * s) → s = 1)
    {a : MulAut S} (ha : ∀ b : MulAut S, a * b = b * a) : a = 1 := by
  refine MulEquiv.ext fun s => ?_
  have h1 : ∀ t : S, a s * a t * (a s)⁻¹ = s * a t * s⁻¹ := by
    intro t
    have := congrArg (fun φ : MulAut S => φ t) (ha (MulAut.conj s))
    simpa [MulAut.conj_apply] using this
  have h2 : (s⁻¹ * a s) = 1 := by
    apply hS
    intro t'
    obtain ⟨t, rfl⟩ := a.surjective t'
    have := h1 t
    calc s⁻¹ * a s * a t = s⁻¹ * (a s * a t * (a s)⁻¹) * a s := by group
      _ = s⁻¹ * (s * a t * s⁻¹) * a s := by rw [this]
      _ = a t * (s⁻¹ * a s) := by group
  simpa using (mul_eq_one_iff_eq_inv.mp h2).symm

open Equiv Equiv.Perm in
theorem eq_one_of_comm_gens5 : ∀ g : Perm (Fin 5),
    g * (swap 0 1 * swap 1 2) = (swap 0 1 * swap 1 2) * g →
    g * (swap 2 3 * swap 3 4) = (swap 2 3 * swap 3 4) * g → g = 1 := by
  decide +kernel

open Equiv in
open Equiv.Perm in
lemma evenb_apply_inv_self {m : ℕ} (f : Perm (Fin m)) (x : Fin m) : f (f⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def]
  exact f.apply_symm_apply x

theorem exists_commutator_perm_three : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 →
    ∃ a b : Equiv.Perm (Fin 3), σ = a * b * a⁻¹ * b⁻¹ := by
  decide +kernel

theorem exists_conj_eq_of_conj_eq_mulAutCongr {S G : Type*} [Group S] [Group G] (e : S ≃* G) {β : MulAut S}
    {g : G} (hg : MulAut.conj g = MulAut.congr e β) : ∃ a : S, MulAut.conj a = β := by
  refine ⟨e.symm g, (MulAut.congr e).injective ?_⟩
  rw [← hg]
  ext y
  simp [MulAut.congr_apply, MulAut.conj_apply]

theorem exists_conj_mul_order_three :
    ∀ x : Equiv.Perm (Fin 3), x ≠ 1 →
      ∃ g : Equiv.Perm (Fin 3), x * (g * x * g⁻¹) ≠ 1 ∧ (x * (g * x * g⁻¹)) ^ 3 = 1 := by
  decide +kernel

theorem exists_conj_mul_pow {G : Type*} [Group G] (c : G) (β : MulAut G) (n : ℕ) :
    ∃ z : G, (MulAut.conj c * β) ^ n = MulAut.conj z * β ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (β ^ n) c, ?_⟩
    rw [pow_succ, hz, pow_succ]
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply, mul_assoc]

theorem exists_conj_of_equiv {Y T : Type} [Group Y] [Group T] (e : Y ≃* T)
    (h : ∀ φ : MulAut T, ∃ g : T, φ = MulAut.conj g) (α : MulAut Y) :
    ∃ t : Y, α = MulAut.conj t := by
  obtain ⟨g, hg⟩ := h (MulAut.congr e α)
  refine ⟨e.symm g, ?_⟩
  ext y
  have h1 := congrArg (fun φ : MulAut T => e.symm (φ (e y))) hg
  simpa [MulAut.congr_apply] using h1

theorem exists_induced_aut {L G₀ : Type*} [Group L] [Group G₀] (π : L →* G₀)
    (hπ : Function.Surjective π) (ψ : MulAut L) (hψ : ∀ l, π (ψ l) = 1 ↔ π l = 1) :
    ∃ θ : MulAut G₀, ∀ l, θ (π l) = π (ψ l) := by
  let θ₀ : L →* G₀ := π.comp ψ.toMonoidHom
  have hk : π.ker ≤ θ₀.ker := fun l hl =>
    MonoidHom.mem_ker.mpr ((hψ l).mpr (MonoidHom.mem_ker.mp hl))
  let θ : G₀ →* G₀ := π.liftOfSurjective hπ ⟨θ₀, hk⟩
  have hθ : ∀ l, θ (π l) = π (ψ l) := fun l =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ l
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨l, rfl⟩ := hπ g
    rw [hθ] at hg
    exact (hψ l).mp hg
  have hsurj : Function.Surjective θ := by
    intro g
    obtain ⟨l, rfl⟩ := hπ g
    obtain ⟨l', rfl⟩ := ψ.surjective l
    exact ⟨π l', hθ l'⟩
  exact ⟨MulEquiv.ofBijective θ ⟨hinj, hsurj⟩, hθ⟩

theorem exists_noncomm_of_conj_injective {P : Type*} [Group P] [Nontrivial P]
    (hinj : Function.Injective (MulAut.conj : P →* MulAut P)) : ∃ a b : P, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := exists_ne (1 : P)
  apply ha
  apply hinj
  ext y
  rw [MulAut.conj_apply, map_one, MulAut.one_apply, hcon a y, mul_inv_cancel_right]

theorem exists_swap_of_sq_one : ∀ σ : Equiv.Perm (Fin 3), σ * σ = 1 → σ ≠ 1 →
    ∃ i j, i ≠ j ∧ σ = Equiv.swap i j := by decide

open Equiv Equiv.Perm in
theorem fix_or_swap {a b : Fin 7} (hab : a ≠ b) {g : Perm (Fin 7)}
    (h : g * swap a b = swap a b * g) :
    (g a = a ∧ g b = b) ∨ (g a = b ∧ g b = a) := by
  have e := congrArg (fun π : Perm (Fin 7) => π a) h
  simp only [Perm.mul_apply, swap_apply_left] at e
  by_cases h1 : g a = a
  · left
    rw [h1, swap_apply_left] at e
    exact ⟨h1, e⟩
  · by_cases h2 : g a = b
    · right
      rw [h2, swap_apply_right] at e
      exact ⟨h2, e⟩
    · exfalso
      rw [swap_apply_of_ne_of_ne h1 h2] at e
      exact hab (g.injective e).symm

theorem fix_or_swap_of_commute {σ : Equiv.Perm (Fin 7)}
    (h : σ * Equiv.swap 0 1 = Equiv.swap 0 1 * σ) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h0 := congrArg (fun τ : Equiv.Perm (Fin 7) => τ 0) h
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h0
  by_cases ha : σ 0 = 0
  · left
    refine ⟨ha, ?_⟩
    rw [ha] at h0
    simpa using h0
  · by_cases hb : σ 0 = 1
    · right
      refine ⟨hb, ?_⟩
      rw [hb] at h0
      simpa using h0
    · exfalso
      rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h0
      exact absurd (σ.injective h0) (by decide)

theorem forall_eq_conj_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∀ α : MulAut X, ∃ g, α = MulAut.conj g) : ∀ α : MulAut Y, ∃ g, α = MulAut.conj g := by
  intro α
  obtain ⟨g, hg⟩ := h ((MulAut.congr e).symm α)
  refine ⟨e g, ?_⟩
  have := congrArg (MulAut.congr e) hg
  rw [MulEquiv.apply_symm_apply] at this
  rw [this]
  ext y
  simp [MulAut.congr_apply, MulAut.conj_apply]

theorem fpf_aux : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 3 = 1 → ∀ i, σ i ≠ i := by decide

theorem hom_mul_apply {G V : Type*} [Group G] [Group V] (ρ : G →* MulAut V) (a b : G) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by simp

open scoped Pointwise in
open Equiv in
theorem hord_perm (s : Perm (Fin 7)) : ∃ n : ℕ, 0 < n ∧ s ^ n = 1 :=
  ⟨Nat.card (Perm (Fin 7)), Nat.card_pos, pow_card_eq_one'⟩

theorem intertwine_of_conj {G : Type*} [Group G] {α β δ : MulAut G} (h : δ * α * δ⁻¹ = β)
    (x : G) : β (δ x) = δ (α x) := by
  rw [← h]
  simp [MulAut.mul_apply]

theorem intertwine_pow {K Q : Type*} [Group K] [Group Q] (π : K →* Q) (α : MulAut K)
    (β : MulAut Q) (h : ∀ k, π (α k) = β (π k)) (m : ℕ) (k : K) :
    π ((α ^ m) k) = (β ^ m) (π k) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih, h]

theorem inv_mul_conj_mul {G : Type*} [Group G] (β : MulAut G) (x : G) :
    β⁻¹ * MulAut.conj x * β = MulAut.conj (β⁻¹ x) := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]

theorem invol_apply {L : Type*} [Group L] {β : MulAut L} (h2 : β ^ 2 = 1) (z : L) :
    β (β z) = z := by
  have h := congrArg (fun φ : MulAut L => φ z) h2
  rw [pow_two, MulAut.mul_apply, MulAut.one_apply] at h
  exact h

theorem ksMulAut_congr_trans {A B C : Type} [Group A] [Group B] [Group C] (ψ : A ≃* B) (β : B ≃* C)
    (α : MulAut A) : MulAut.congr (ψ.trans β) α = MulAut.congr β (MulAut.congr ψ α) := rfl

theorem mulAut_congr_apply_apply {K X : Type*} [Group K] [Group X] (E : K ≃* X) (c : MulAut K)
    (x : K) : MulAut.congr E c (E x) = E (c x) := by
  simp [MulAut.congr_apply]

theorem mulAut_congr_eq {M : Type*} [Group M] (κ : MulAut M) (β : MulAut M) :
    MulAut.congr κ β = κ * β * κ⁻¹ := rfl

theorem mulAut_congr_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (f : MulAut H) (x : G) : MulAut.congr e.symm f x = e.symm (f (e x)) :=
  rfl

theorem mulAut_congr_symm_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (α : MulAut X) :
    MulAut.congr e.symm (MulAut.congr e α) = α := by
  ext x
  simp [MulAut.congr_apply]

theorem mulAut_conj_commute_of_fixed {R : Type*} [Group R] {φ : MulAut R} {r : R} (h : φ r = r) :
    MulAut.conj r * φ = φ * MulAut.conj r := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, h]

theorem mulAut_mul_conj_inv {Y : Type} [Group Y] (δ : MulAut Y) (g : Y) :
    δ * (MulAut.conj g)⁻¹ = MulAut.conj (δ g⁻¹) * δ := by
  refine MulEquiv.ext fun x => ?_
  simp [MulAut.mul_apply, map_mul, map_inv]

theorem mulAut_pow_apply {G : Type} [Group G] (ψ : MulAut G) (m : ℕ) (x : G) :
    (ψ ^ m) x = ψ^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Function.iterate_succ_apply, ← ih]
    rfl

theorem mul_comm_of_conj_apply_eq {G : Type*} [Group G] {s y : G} (h : MulAut.conj s y = y) :
    y * s = s * y := by
  rw [MulAut.conj_apply] at h
  calc y * s = s * y * s⁻¹ * s := by rw [h]
    _ = s * y := by group

theorem mul_conj_eq_of_apply {X : Type*} [Group X] {η : MulAut X} {x : X}
    (hηx : η x = x) : η * MulAut.conj x = MulAut.conj x * η := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hηx]

theorem okCl_exists_conj_swap :
    ∀ (i j i' j' : Fin 4), i ≠ j → i' ≠ j' →
      ∃ σ : Equiv.Perm (Fin 4), σ * Equiv.swap i j * σ⁻¹ = Equiv.swap i' j' := by
  decide +kernel

theorem om_mulAut_pow_apply {X : Type*} [Group X] (ψ : MulAut X) (m : ℕ) (x : X) :
    (ψ ^ m) x = ψ^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Function.iterate_succ_apply, ← ih]
    rfl

theorem out_of_equiv {R M : Type*} [Group R] [Group M] (e : R ≃* M)
    (h : ∀ φ : MulAut M, φ ^ 3 = 1 → ∃ r, φ = MulAut.conj r) :
    ∀ φ : MulAut R, φ ^ 3 = 1 → ∃ r, φ = MulAut.conj r := by
  intro φ hφ
  let ψ : MulAut M := (e.symm.trans φ).trans e
  have hψ : ψ ^ 3 = 1 := by
    ext m
    have := congrArg (fun χ : MulAut R => χ (e.symm m)) hφ
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at this
    simp [ψ, pow_succ, MulAut.mul_apply, this]
  obtain ⟨m₀, hm₀⟩ := h ψ hψ
  refine ⟨e.symm m₀, ?_⟩
  ext x
  have := congrArg (fun χ : MulAut M => χ (e x)) hm₀
  simp only [ψ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply] at this
  rw [MulAut.conj_apply]
  apply e.injective
  rw [this]
  simp

theorem perm3_conj : ∀ σ ρ : Equiv.Perm (Fin 3), ρ ^ 3 = 1 → ρ ≠ 1 →
    σ * ρ * σ⁻¹ = ρ ∨ σ * ρ * σ⁻¹ = ρ⁻¹ := by
  decide

theorem perm3_conj_inv : ∀ a b : Equiv.Perm (Fin 3), a ≠ 1 → a * a = 1 → b ≠ 1 →
    b * b * b = 1 → a * b * a⁻¹ * b = 1 := by
  decide

open Equiv in
theorem perm3_conj_ne_self : ∀ A R : Perm (Fin 3), A * A = 1 → A ≠ 1 → R ^ 3 = 1 → R ≠ 1 →
    R * A * R⁻¹ ≠ A := by decide

theorem perm3_cyclic : ∀ α β : Equiv.Perm (Fin 3), α ≠ 1 → α ^ 3 = 1 → β ^ 3 = 1 →
    β = 1 ∨ β = α ∨ β = α ^ 2 := by
  decide

theorem perm3_eq_or_eq_inv : ∀ a b : Equiv.Perm (Fin 3), a ^ 3 = 1 → a ≠ 1 → b ^ 3 = 1 →
    b ≠ 1 → b = a ∨ b = a⁻¹ := by
  decide +kernel

theorem perm3_exists_order_three_prod : ∀ a : Equiv.Perm (Fin 3), a ≠ 1 →
    ∃ b : Equiv.Perm (Fin 3), (a * (b * a * b⁻¹)) ^ 3 = 1 ∧ a * (b * a * b⁻¹) ≠ 1 := by
  decide +kernel

theorem perm3_fpf : ∀ γ : Equiv.Perm (Fin 3), γ ^ 3 = 1 → γ ≠ 1 → ∀ i, γ i ≠ i := by decide

theorem perm3_inv : ∀ σ τ : Equiv.Perm (Fin 3), σ * σ = 1 → σ ≠ 1 → τ ^ 3 = 1 → τ ≠ 1 →
    σ * τ * σ⁻¹ = τ⁻¹ := by
  decide

theorem perm3_involution_fixed : ∀ τ : Equiv.Perm (Fin 3), τ * τ = 1 → ∃ j, τ j = j := by decide

theorem perm3_odd_order_fact : ∀ σ τ : Equiv.Perm (Fin 3), σ ^ 3 = 1 → τ ^ 3 = 1 → τ ≠ 1 →
    σ = 1 ∨ σ = τ ∨ σ = τ ^ 2 := by decide

theorem perm3_sq_of_pow_four : ∀ x : Equiv.Perm (Fin 3), x ^ 4 = 1 → x * x = 1 := by decide

theorem perm3_sq_or_cube : ∀ a : Equiv.Perm (Fin 3), a ^ 2 = 1 ∨ a ^ 3 = 1 := by decide

theorem perm3a : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → b * b = 1 → a ≠ 1 → b ≠ 1 → a ≠ b →
    (a * b) ^ 3 = 1 := by
  decide

set_option synthInstance.maxSize 1024 in
theorem perm3c : ∀ a b c : Equiv.Perm (Fin 3), a * a = 1 → b * b = 1 → a ≠ 1 → b ≠ 1 → a ≠ b →
    c = 1 ∨ c = a ∨ c = b ∨ c = a * b ∨ c = b * a ∨ c = a * b * a := by
  decide

open Equiv in
theorem perm4_center : ∀ x : Perm (Fin 4), x * swap 0 1 = swap 0 1 * x →
    x * swap 1 2 = swap 1 2 * x → x * swap 2 3 = swap 2 3 * x → x = 1 := by
  decide +kernel

open Equiv in
theorem perm4_commute_cases : ∀ c σ : Perm (Fin 4), c ^ 3 = 1 → c ≠ 1 → σ * c = c * σ →
    σ = 1 ∨ σ = c ∨ σ = c ^ 2 := by
  decide

theorem perm4_pow_twelve : ∀ σ : Equiv.Perm (Fin 4), σ ^ 12 = 1 := by decide +kernel

theorem permCongrHom_apply_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (y : β) :
    e.permCongrHom σ y = e (σ (e.symm y)) := rfl

theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) :
    Equiv.permCongrHom e (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext x
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  by_cases hxa : x = e a
  · subst hxa
    simp
  · by_cases hxb : x = e b
    · subst hxb
      simp
    · have ha : e.symm x ≠ a := fun h => hxa (by rw [← h, Equiv.apply_symm_apply])
      have hb : e.symm x ≠ b := fun h => hxb (by rw [← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.apply_symm_apply]

theorem perm_apply_inv (σ : Equiv.Perm (Fin 8)) (x : Fin 8) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

open Equiv in
theorem perm_apply_inv_self {α : Type*} (σ : Perm α) (p : α) : σ (σ⁻¹ p) = p := by simp

theorem perm_center_trivial {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ τ : Equiv.Perm (Fin m), σ * τ = τ * σ) : σ = 1 := by
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext fun x => by simpa using h x)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, σ a} : Finset (Fin m))) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
  have hca : c ≠ a := fun h => hc (by simp [h])
  have hcb : c ≠ σ a := fun h => hc (by simp [h])
  have h1 := congrArg (fun f : Equiv.Perm (Fin m) => f a) (hσ (Equiv.swap a c))
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
  rw [Equiv.swap_apply_of_ne_of_ne ha hcb.symm] at h1
  exact hca (σ.injective h1)

theorem perm_central_eq_one {n : ℕ} (hn : 3 ≤ n) (z : Equiv.Perm (Fin n))
    (hz : ∀ w : Equiv.Perm (Fin n), w * z = z * w) : z = 1 := by
  refine Equiv.ext fun i => ?_
  by_contra hne
  have hzi : z i ≠ i := fun h => hne (by simpa using h)
  obtain ⟨k, hki, hkz⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ z i := by
    by_contra hall
    push Not at hall
    have : Finset.univ ⊆ ({i, z i} : Finset (Fin n)) := fun k _ => by
      by_cases hk : k = i
      · simp [hk]
      · simp [hall k hk]
    have h2 := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := Finset.card_le_two (a := i) (b := z i)
    omega
  have h1 := congrArg (fun f : Equiv.Perm (Fin n) => f i) (hz (Equiv.swap i k))
  simp only [Equiv.Perm.mul_apply] at h1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzi hkz.symm] at h1
  exact hki (z.injective h1).symm

theorem perm_comm_apply {n : ℕ} {τ c : Equiv.Perm (Fin n)} (h : τ * c = c * τ) (p : Fin n) :
    τ (c p) = c (τ p) := by
  have := congrArg (fun f : Equiv.Perm (Fin n) => f p) h
  simpa [Equiv.Perm.mul_apply] using this

open Equiv in
theorem perm_cube_cases : ∀ c : Perm (Fin 3), c ^ 3 = 1 → c ≠ 1 →
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0) ∨ (c 0 = 2 ∧ c 1 = 0 ∧ c 2 = 1) := by decide

theorem perm_fin_three_central_eq_one :
    ∀ σ : Equiv.Perm (Fin 3), (∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ) → σ = 1 := by
  decide

theorem perm_fin_three_fix_two :
    ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide

open scoped Pointwise in
open Equiv in
theorem perm_five_center : ∀ σ : Perm (Fin 5), σ * swap 0 1 = swap 0 1 * σ →
    σ * swap 1 2 = swap 1 2 * σ → σ * swap 2 3 = swap 2 3 * σ → σ * swap 3 4 = swap 3 4 * σ →
    σ = 1 := by decide +kernel

theorem perm_four_center : ∀ σ : Equiv.Perm (Fin 4),
    (∀ ρ : Equiv.Perm (Fin 4), σ * ρ = ρ * σ) → σ = 1 := by
  decide +kernel

theorem perm_four_eq_one : ∀ x : Equiv.Perm (Fin 4),
    x * Equiv.swap 0 1 = Equiv.swap 0 1 * x →
    x * (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) =
      (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * x → x = 1 := by
  decide

theorem perm_four_pow : ∀ g : Equiv.Perm (Fin 4), g ^ 3 = 1 ∨ g ^ 4 = 1 := by
  decide

theorem perm_seven_pow_three : ∀ σ : Equiv.Perm (Fin 7), σ ^ 9 = 1 → σ ^ 3 = 1 := by
  intro σ h9
  rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd] at h9 ⊢
  intro n hn
  have h1 := Equiv.Perm.two_le_of_mem_cycleType hn
  have h2 : n ≤ 7 := (Equiv.Perm.le_card_supportFinset_of_mem_cycleType hn).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 7))
  have h3 := h9 n hn
  interval_cases n <;> omega

open Equiv in
theorem perm_six_pow_four (t : Perm (Fin 6)) (h : t ^ 16 = 1) : t ^ 4 = 1 := by
  have h16 : orderOf t ∣ 16 := orderOf_dvd_of_pow_eq_one h
  refine orderOf_dvd_iff_pow_eq_one.mp ?_
  rw [← Perm.lcm_cycleType]
  refine Multiset.lcm_dvd.mpr fun n hn => ?_
  have hd : n ∣ 16 := (Perm.dvd_of_mem_cycleType hn).trans h16
  have hle : n ≤ 6 := (Perm.le_card_supportFinset_of_mem_cycleType hn).trans
    ((Finset.card_le_univ _).trans (by simp))
  have hpos : 0 < n := Nat.pos_of_dvd_of_pos hd (by norm_num)
  interval_cases n <;> omega

theorem perm_three : ∀ σ : Equiv.Perm (Fin 3), (∀ i, σ i ≠ i) → σ ^ 3 = 1 ∧ σ ≠ 1 := by decide

theorem perm_three_aut_inner (α : MulAut (Equiv.Perm (Fin 3))) :
    ∃ g : Equiv.Perm (Fin 3), ∀ x, α x = g * x * g⁻¹ := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hall : ∀ x : Equiv.Perm (Fin 3), ∃ (i : Fin 2) (j : Fin 3), x = c ^ (j : ℕ) * a ^ (i : ℕ) := by
    decide
  have hrel : ∀ p q : Equiv.Perm (Fin 3),
      (p * p = 1 ∧ q * q * q = 1 ∧ p ≠ 1 ∧ q ≠ 1 ∧ p * q * p⁻¹ = q⁻¹) →
        ∃ g : Equiv.Perm (Fin 3), g * a * g⁻¹ = p ∧ g * c * g⁻¹ = q := by
    decide
  have ha2 : a * a = 1 := by decide
  have hc3 : c * c * c = 1 := by decide
  have ha1 : a ≠ 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have hac : a * c * a⁻¹ = c⁻¹ := by decide
  have h1 : α a * α a = 1 := by rw [← map_mul, ha2, map_one]
  have h2 : α c * α c * α c = 1 := by rw [← map_mul, ← map_mul, hc3, map_one]
  have h3 : α a ≠ 1 := fun h => ha1 (α.injective (by rw [h, map_one]))
  have h4 : α c ≠ 1 := fun h => hc1 (α.injective (by rw [h, map_one]))
  have h5 : α a * α c * (α a)⁻¹ = (α c)⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul, hac, map_inv]
  obtain ⟨g, hga, hgc⟩ := hrel _ _ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨g, fun x => ?_⟩
  obtain ⟨i, j, rfl⟩ := hall x
  rw [map_mul, map_pow, map_pow, ← hga, ← hgc, conj_pow, conj_pow]
  group

theorem perm_three_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        σ = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
  revert σ
  decide

open Equiv in
theorem perm_three_center :
    ∀ σ : Perm (Fin 3), (∀ τ : Perm (Fin 3), σ * τ = τ * σ) → σ = 1 := by
  decide

theorem perm_three_eq_of_comm_inv :
    ∀ σ τ : Equiv.Perm (Fin 3), τ * τ = 1 → τ ≠ 1 → σ * τ = τ * σ → σ = 1 ∨ σ = τ := by
  decide

theorem perm_three_exists_conj_mul : ∀ x : Equiv.Perm (Fin 3), x * x = 1 → x ≠ 1 →
    ∃ g : Equiv.Perm (Fin 3), (x * (g * x * g⁻¹)) ^ 3 = 1 ∧ x * (g * x * g⁻¹) ≠ 1 := by decide +kernel

theorem perm_three_exists_cycle : ∃ r : Equiv.Perm (Fin 3), r * r * r = 1 ∧ r ≠ 1 := by decide

theorem perm_three_key : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 →
    (∀ c : Equiv.Perm (Fin 3), (g * (c * g * c⁻¹)) ^ 2 = 1) → g = 1 := by
  decide +kernel

theorem perm_three_mul_cube : ∀ a b : Equiv.Perm (Fin 3), a ^ 3 = 1 → b ^ 3 = 1 → (a * b) ^ 3 = 1 := by
  decide

theorem perm_three_pow_six : ∀ σ : Equiv.Perm (Fin 3), σ ^ 6 = 1 := by decide

open scoped Matrix in
open Equiv in
theorem perm_words : ∀ σ : Perm (Fin 3), σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 1 2 ∨
    σ = swap 0 1 * swap 1 2 ∨ σ = swap 1 2 * swap 0 1 ∨
      σ = swap 0 1 * swap 1 2 * swap 0 1 := by decide

open Equiv in
theorem pinv_apply_self {α : Type*} (σ : Perm α) (p : α) : σ⁻¹ (σ p) = p := by simp

theorem pow5_eq (y : Equiv.Perm (Fin 1408)) : y * y * (y * y) * y = y ^ 5 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem pow_apply_ne {X : Type*} [Group X] {τ : MulAut X} {a : X}
    (h3 : (τ ^ 3) a = a) (h1 : τ a ≠ a) (h2 : (τ ^ 2) a ≠ a) {n : ℕ} (hn : ¬ 3 ∣ n) :
    (τ ^ n) a ≠ a := by
  have hk : ∀ m r : ℕ, (τ ^ (3 * m + r)) a = (τ ^ r) a := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) + r = 3 + (3 * m + r) by ring, pow_add, MulAut.mul_apply, ih]
      rw [show (τ ^ 3) ((τ ^ r) a) = (τ ^ r) ((τ ^ 3) a) by
        rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_add, ← pow_add, add_comm], h3]
  have hn' : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [hn', hk]
  rcases hr with hr | hr <;> rw [hr]
  · simpa using h1
  · exact h2

theorem pow_apply_of_apply_eq {W : Type} [CommGroup W] {a : MulAut W} {w : W} (h : a w = w) :
    ∀ k : ℕ, (a ^ k) w = w
  | 0 => rfl
  | k + 1 => by rw [pow_succ, MulAut.mul_apply, h, pow_apply_of_apply_eq h k]

open Equiv in
theorem pow_four_of_pow_eight : ∀ σ : Perm (Fin 5), σ ^ 8 = 1 → σ ^ 4 = 1 := by
  decide +kernel

theorem pow_four_or_pow_three (g : Equiv.Perm (Fin 4)) : g ^ 4 = 1 ∨ g ^ 3 = 1 := by
  revert g
  decide +kernel

theorem pow_transport_apply {Q A : Type*} [Group Q] [Group A] (e : Q ≃* A) (α : MulAut Q) (k : ℕ)
    (x : A) : (((e.symm.trans α).trans e : MulAut A) ^ k) x = e ((α ^ k) (e.symm x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, pow_succ', MulAut.mul_apply]
    simp

theorem qa_no_commute : ∀ y : Equiv.Perm (Fin 5), y ^ 5 = 1 → y ≠ 1 →
    ∀ t : Equiv.Perm (Fin 5), t * t = 1 → t ≠ 1 → t * y ≠ y * t := by decide +kernel

theorem s3_cent : ∀ τ π : Equiv.Perm (Fin 3), τ * τ = 1 → τ ≠ 1 → π * τ = τ * π →
    π = 1 ∨ π = τ := by
  decide +kernel

theorem s3_comm : ∀ a b : Equiv.Perm (Fin 3), a ^ 3 = 1 → b ^ 3 = 1 → a * b = b * a := by
  decide

theorem s3_comm_inv : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → a ≠ 1 → b ^ 3 = 1 → b ≠ 1 →
    a * b * a⁻¹ * b = 1 := by decide

theorem s3_comm_sq : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → b * b = 1 → a * b = b * a →
    a = 1 ∨ b = 1 ∨ a = b := by decide

theorem s3_cube_of_no_fix (τ : Equiv.Perm (Fin 3)) : (∀ a, τ a ≠ a) → τ ^ 3 = 1 := by
  revert τ
  decide

theorem s3_exists_ne : ∀ τ : Equiv.Perm (Fin 3), ∃ π : Equiv.Perm (Fin 3), π ≠ 1 ∧ π ≠ τ := by
  decide +kernel

theorem s3_key : ∀ x : Equiv.Perm (Fin 3), (∀ c : Equiv.Perm (Fin 3), (x * (c * x * c⁻¹)) ^ 2 = 1) →
    x = 1 := by
  decide +kernel

theorem s3_no_commuting : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → b * b = 1 → a ≠ 1 → b ≠ 1 →
    a ≠ b → a * b ≠ b * a := by decide

theorem sec9ci_dbl_sq {α : Type*} [DecidableEq α] {u v w z : α} (huv : u ≠ v) (huw : u ≠ w)
    (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    (Equiv.swap u v * Equiv.swap w z) * (Equiv.swap u v * Equiv.swap w z) = 1 := by
  have hd : Equiv.Perm.Disjoint (Equiv.swap u v) (Equiv.swap w z) :=
    Equiv.Perm.disjoint_swap_swap (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, or_false, not_or]
      exact ⟨⟨huv, huw, huz⟩, ⟨hvw, hvz⟩, hwz⟩)
  rw [Commute.mul_mul_mul_comm hd.commute.symm (Equiv.swap u v) (Equiv.swap w z),
    Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one]

open Equiv in
theorem share_of_not_commute_swap {α : Type*} [DecidableEq α] {x y u v : α}
    (h : swap x y * swap u v ≠ swap u v * swap x y) : x = u ∨ x = v ∨ y = u ∨ y = v := by
  by_contra hne
  push Not at hne
  obtain ⟨hxu, hxv, hyu, hyv⟩ := hne
  by_cases hxy : x = y
  · rw [hxy, swap_self] at h
    exact h rfl
  by_cases huv : u = v
  · rw [huv, swap_self] at h
    exact h rfl
  exact h (Perm.Disjoint.commute (Perm.disjoint_swap_swap (by simp [hxy, hxu, hxv, hyu, hyv, huv])))

open Equiv in
open Equiv.Perm in
theorem sigma_sq_apply {n : ℕ} {σ : Perm (Fin n)} (hσ : σ * σ = 1)
    (x : Fin n) : σ (σ x) = x := by
  simpa using Perm.ext_iff.1 hσ x

theorem sps_descent {J Q H : Type} [Group J] [Group Q] [Group H] (ψ : J →* Q)
    (hψ : Function.Surjective ψ) (ι : H →* MulAut J)
    (h : ∀ c j, ψ j = 1 → ψ (ι c j) = 1) :
    ∃ θ : H →* MulAut Q, ∀ c j, θ c (ψ j) = ψ (ι c j) := by
  have key : ∀ c : H, ∃ f : Q →* Q, ∀ j, f (ψ j) = ψ (ι c j) := by
    intro c
    refine ⟨ψ.liftOfSurjective hψ ⟨ψ.comp (ι c).toMonoidHom, fun j hj => h c j hj⟩, fun j => ?_⟩
    simp
  choose F hF using key
  have hmul : ∀ c d : H, ∀ q, F (c * d) q = F c (F d q) := by
    intro c d q
    obtain ⟨j, rfl⟩ := hψ q
    rw [hF, hF, hF]
    simp
  have hone : ∀ q, F 1 q = q := by
    intro q
    obtain ⟨j, rfl⟩ := hψ q
    rw [hF]
    simp
  let θ' : ∀ c : H, MulAut Q := fun c =>
    { toFun := F c
      invFun := F c⁻¹
      left_inv := fun q => by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun q => by rw [← hmul, mul_inv_cancel, hone]
      map_mul' := (F c).map_mul }
  refine ⟨{ toFun := θ', map_one' := ?_, map_mul' := ?_ }, fun c j => hF c j⟩
  · ext q; exact hone q
  · intro a b; ext q; exact hmul a b q

open Equiv Equiv.Perm in
theorem supp_pres {n : ℕ} {σ v : Perm (Fin n)} (h : σ * v = v * σ) {x : Fin n} (hx : v x ≠ x) :
    v (σ x) ≠ σ x := by
  intro hc
  apply hx
  have h1 : σ (v x) = v (σ x) := by simpa using congrArg (fun f : Perm (Fin n) => f x) h
  rw [hc] at h1
  exact σ.injective h1

theorem swap_comm_of_fixed {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {x y : α}
    (hx : σ x = x) (hy : σ y = y) : σ * Equiv.swap x y = Equiv.swap x y * σ := by
  have h := Equiv.swap_apply_apply σ x y
  rw [hx, hy, eq_comm, mul_inv_eq_iff_eq_mul] at h
  exact h

lemma swap_commute_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_swap_swap
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.mem_cons, hab, hac, had]
  · simp [List.mem_cons, hbc, hbd]
  · simp [List.mem_cons, hcd]
  · simp [List.nodup_cons]

theorem swap_conj_eq {N : ℕ} (π : Equiv.Perm (Fin N)) (a b : Fin N) :
    π * Equiv.swap a b * π⁻¹ = Equiv.swap (π a) (π b) := by
  refine Equiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ := π.surjective x
  show π (Equiv.swap a b (π.symm (π y))) = Equiv.swap (π a) (π b) (π y)
  rw [Equiv.symm_apply_apply]
  exact (π.injective.swap_apply a b y).symm

open Equiv in
theorem swap_mul_swap_comm_of_pairwise_ne {k : ℕ} {a b c d : Fin k} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swap a b * swap c d = swap c d * swap a b := by
  have h : Perm.Disjoint (swap a b) (swap c d) := by
    rw [Perm.disjoint_iff_disjoint_supportFinset, Perm.supportFinset_swap hab, Perm.supportFinset_swap hcd]
    simp [Finset.disjoint_left, hac, had, hbc, hbd]
  exact h.commute.eq

theorem swap_mul_swap_cube {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  ext x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq]
  by_cases hxa : x = a
  · subst hxa
    simp [Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
  by_cases hxb : x = b
  · subst hxb
    simp [Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
  by_cases hxc : x = c
  · subst hxc
    simp [Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
  simp [Equiv.swap_apply_def, hxa, hxb, hxc]

open Equiv in
theorem swap_mul_swap_ne_one : swap (0 : Fin 4) 1 * swap 2 3 ≠ 1 := by
  decide

open Equiv in
open Equiv.Perm in
theorem swap_ne_one {a b : Fin 5} (hab : a ≠ b) : (swap a b : Perm (Fin 5)) ≠ 1 := by
  intro h
  have := congrArg (fun f : Perm (Fin 5) => f a) h
  simp [swap_apply_left] at this
  exact hab this.symm

open Equiv in
theorem swap_ne_one' {a b : Fin 7} (h : a ≠ b) : swap a b ≠ 1 := by
  intro h1
  have := congrArg (fun f : Perm (Fin 7) => f a) h1
  simp [Equiv.swap_apply_left] at this
  exact h this.symm

open Equiv in
theorem swap_noncomm : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    swap a b * swap c d ≠ swap c d * swap a b →
    (swap a b * swap c d) ^ 3 = 1 ∧ swap a b * swap c d ≠ 1 := by
  decide +kernel

open Equiv in
theorem swaps_comm_disj : ∀ a b c d : Fin 5, a ≠ b → c ≠ d → swap a b ≠ swap c d →
    swap a b * swap c d = swap c d * swap a b → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by decide

theorem sym5_center : ∀ σ : Equiv.Perm (Fin 5), (∀ τ : Equiv.Perm (Fin 5), σ * τ = τ * σ) →
    σ = 1 := by
  decide +kernel

theorem szh2_pow_apply_eq {H : Type*} [Group H] (α : MulAut H) {x : H} (hx : α x = x) (k : ℕ) :
    (α ^ k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, MulAut.mul_apply, hx, ih]

open Equiv in
theorem threeCycle_apply_of_ne {α : Type*} [DecidableEq α] {a b c x : α} (ha : x ≠ a)
    (hb : x ≠ b) (hc : x ≠ c) : (swap a b * swap a c) x = x := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha hc, swap_apply_of_ne_of_ne ha hb]

theorem uc22s218_conj_injective {X : Type*} [Group X] (h : ∀ x : X, (∀ y, y * x = x * y) → x = 1) :
    Function.Injective (MulAut.conj : X →* MulAut X) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  apply h
  intro y
  have := congrArg (fun φ : MulAut X => φ y) hx
  simp only [MulAut.conj_apply, MulAut.one_apply] at this
  exact (mul_inv_eq_iff_eq_mul.1 this).symm

theorem wsup_conj_apply {G : Type*} [Group G] (g x : G) :
    (MulAut.conj g).toMonoidHom x = g * x * g⁻¹ := rfl

theorem zpow_fix_of {X : Type} [Group X] {f : MulAut X} {l : X} (h : f l = l)
    (a : ℤ) : (f ^ a) l = l :=
  (MulAction.stabilizer (MulAut X) l).zpow_mem (show f ∈ MulAction.stabilizer (MulAut X) l from h) a

section

open Equiv
variable {m : ℕ}

theorem swap_not_comm {p q s : Fin m} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    swap p q * swap p s ≠ swap p s * swap p q := by
  intro h
  have := congrArg (fun σ : Perm (Fin m) => σ p) h
  simp only [Perm.mul_apply, swap_apply_left] at this
  rw [swap_apply_of_ne_of_ne hps.symm hqs.symm, swap_apply_of_ne_of_ne hpq.symm hqs] at this
  exact hqs this.symm

end

section

open Equiv
variable {n : ℕ}

theorem cbz_mem_pair_of_comm {k l : Fin n} (hkl : k ≠ l) {σ : Perm (Fin n)}
    (h : σ * swap k l = swap k l * σ) : σ k = k ∨ σ k = l := by
  by_contra hne
  push Not at hne
  have h1 := congrArg (fun τ : Perm (Fin n) => τ k) h
  simp only [Perm.mul_apply, swap_apply_left] at h1
  rw [swap_apply_of_ne_of_ne hne.1 hne.2] at h1
  have h2 : σ l = σ k := by rw [h1]
  exact hkl (σ.injective h2).symm

theorem swap_mul_swap_sq {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : (swap a b * swap c d) ^ 2 = 1 := by
  have hcomm : swap a b * swap c d = swap c d * swap a b := by
    have h := swap_apply_apply (swap a b) c d
    rw [swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne had.symm hbd.symm,
      swap_inv] at h
    conv_rhs => rw [h]
    exact (mul_swap_mul_self _ _ _).symm
  rw [sq, mul_assoc, ← mul_assoc (swap c d), ← hcomm, mul_assoc, swap_mul_self, mul_one,
    swap_mul_self]

end

section

open Equiv
variable {α : Type*} [DecidableEq α]

theorem sq_swaps {a s s₁ s₂ t t₁ t₂ : α} (h1 : a ≠ s) (h2 : a ≠ s₁) (h3 : a ≠ s₂) (h4 : a ≠ t)
    (h5 : a ≠ t₁) (h6 : a ≠ t₂) (h7 : s ≠ s₁) (h8 : s ≠ s₂) (h9 : s ≠ t) (h10 : s ≠ t₁) (h11 : s ≠ t₂)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ t) (h14 : s₁ ≠ t₁) (h15 : s₁ ≠ t₂) (h16 : s₂ ≠ t) (h17 : s₂ ≠ t₁)
    (h18 : s₂ ≠ t₂) (h19 : t ≠ t₁) (h20 : t ≠ t₂) (h21 : t₁ ≠ t₂) :
    ((swap a s * swap s₁ s₂) * (swap a t * swap t₁ t₂)) ^ 2 = swap a t * swap a s := by
  have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm; have h4' := h4.symm
  have h5' := h5.symm; have h6' := h6.symm; have h7' := h7.symm; have h8' := h8.symm
  have h9' := h9.symm; have h10' := h10.symm; have h11' := h11.symm; have h12' := h12.symm
  have h13' := h13.symm; have h14' := h14.symm; have h15' := h15.symm; have h16' := h16.symm
  have h17' := h17.symm; have h18' := h18.symm; have h19' := h19.symm; have h20' := h20.symm
  have h21' := h21.symm
  ext z
  simp only [sq, Perm.coe_mul, Function.comp_apply]
  by_cases za : z = a
  · rw [za]; simp [swap_apply_def, *]
  by_cases zs : z = s
  · rw [zs]; simp [swap_apply_def, *]
  by_cases zs₁ : z = s₁
  · rw [zs₁]; simp [swap_apply_def, *]
  by_cases zs₂ : z = s₂
  · rw [zs₂]; simp [swap_apply_def, *]
  by_cases zt : z = t
  · rw [zt]; simp [swap_apply_def, *]
  by_cases zt₁ : z = t₁
  · rw [zt₁]; simp [swap_apply_def, *]
  by_cases zt₂ : z = t₂
  · rw [zt₂]; simp [swap_apply_def, *]
  simp [swap_apply_of_ne_of_ne, za, zs, zs₁, zs₂, zt, zt₁, zt₂]

end

section

open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem conj_swap_mul_swap (τ : Perm α) (a b c d : α) :
    τ * (swap a b * swap c d) * τ⁻¹ = swap (τ a) (τ b) * swap (τ c) (τ d) := by
  rw [swap_apply_apply, swap_apply_apply]
  group

omit [Fintype α] in
theorem swap_mul_comm_of_involution {σ : Perm α} (hσ : σ * σ = 1) (a : α) :
    swap a (σ a) * σ = σ * swap a (σ a) := by
  have h1 : σ (σ a) = a := by
    have := congrArg (fun f : Perm α => f a) hσ
    simpa using this
  have h2 := swap_apply_apply σ a (σ a)
  rw [h1, swap_comm] at h2
  rw [eq_mul_inv_iff_mul_eq] at h2
  exact h2

end

section

open Equiv Equiv.Perm
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
theorem sylInvApply (f : Perm Ω) (x : Ω) : f⁻¹ (f x) = x := f.symm_apply_apply x

end

section

open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem apply_apply_of_mul_self {y : Perm α} (hy : y * y = 1) (x : α) : y (y x) = x := by
  have := congrArg (fun f : Perm α => f x) hy
  simpa using this

theorem commute_swap_preserves_pair {w : Perm α} {x y : α} (hxy : x ≠ y)
    (hw : w * swap x y = swap x y * w) :
    (w x = x ∧ w y = y) ∨ (w x = y ∧ w y = x) := by
  have h1 : swap (w x) (w y) = swap x y := by
    rw [swap_apply_apply, hw, mul_inv_cancel_right]
  have hwxy : w x ≠ w y := fun h => hxy (w.injective h)
  have hx : w x = x ∨ w x = y := by
    by_contra hne
    push Not at hne
    have h2 := congrArg (fun f : Perm α => f (w x)) h1
    simp only [swap_apply_left] at h2
    rw [swap_apply_of_ne_of_ne hne.1 hne.2] at h2
    exact hwxy h2.symm
  have hy : w y = x ∨ w y = y := by
    by_contra hne
    push Not at hne
    have h2 := congrArg (fun f : Perm α => f (w y)) h1
    simp only [swap_apply_right] at h2
    rw [swap_apply_of_ne_of_ne hne.1 hne.2] at h2
    exact hwxy h2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) hwxy
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact absurd (hx.trans hy.symm) hwxy

end

section

open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem swap_mul_comm_of_fix {ρ : Perm α} {a b : α} (ha : ρ a = a) (hb : ρ b = b) :
    swap a b * ρ = ρ * swap a b := by
  rw [mul_swap_eq_swap_mul, ha, hb]

end

section

open Equiv Equiv.Perm
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem zpow_comm_apply {σ g : Perm α} (h : g * σ = σ * g) (a : ℤ) (i : α) :
    g ((σ ^ a) i) = (σ ^ a) (g i) :=
  congrArg (fun f : Perm α => f i) (((show Commute g σ from h).zpow_right a).eq)

end

section

open Subgroup
variable {H : Type*} {Q : Type*} [Group H] [Group Q] {ρ : Q →* MulAut H}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem rho_rho_inv_apply (ρ : Q →* MulAut H) (q : Q) (v : H) : ρ q (ρ q⁻¹ v) = v := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

end

section

open Subgroup
variable {M : Type} [Group M]

end

section

open Subgroup
variable {S : Type*} [Group S]

theorem pow_apply_eq_mul_pow (β : MulAut S) (r : S) (hc : β (r⁻¹ * β r) = r⁻¹ * β r) :
    ∀ k : ℕ, (β ^ k) r = r * (r⁻¹ * β r) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', MulAut.mul_apply, pow_apply_eq_mul_pow β r hc k, map_mul, map_pow, hc,
      pow_succ', ← mul_assoc, mul_inv_cancel_left]

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem conj_conj_inv_apply (g σ : X) : MulAut.conj g ((MulAut.conj g)⁻¹ σ) = σ := by
  simp [mul_assoc]

end

section

open Subgroup
variable {Y : Type} [Group Y] {σ : MulAut Y}

theorem aut_apply_apply (hσ : σ * σ = 1) (y : Y) : σ (σ y) = y := by
  simpa using congrArg (fun f : MulAut Y => f y) hσ

end

section

open Subgroup
variable {Y : Type} {P : Type} [Group Y] [Group P] (e : Y ≃* P)

theorem szT_congr_apply (τ : MulAut Y) (p : P) : MulAut.congr e τ p = e (τ (e.symm p)) := rfl

end

section

open Subgroup Matrix
variable {S : Type} [Group S]

theorem congr_self_eq (g x : MulAut S) : MulAut.congr g x = g * x * g⁻¹ := rfl

end

section

open Subgroup Matrix
variable {X : Type*} [Group X]

theorem apply_inv_apply_mul {α : MulAut X} (hα : α ^ 2 = 1) (m : X) :
    α ((α m)⁻¹ * m) = ((α m)⁻¹ * m)⁻¹ := by
  have hαα : α (α m) = m := by
    rw [← MulAut.mul_apply, ← sq, hα, MulAut.one_apply]
  rw [map_mul, map_inv, hαα, _root_.mul_inv_rev, inv_inv]

end

section

open scoped Pointwise
variable {A : Type*} {U : Type*} [Group A] [Group U]

theorem act_cancel' (ρ : A →* MulAut U) (g : A) (u : U) : ρ g (ρ g⁻¹ u) = u := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem act_inv_cancel (ρ : A →* MulAut U) (g : A) (u : U) : ρ g⁻¹ (ρ g u) = u := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

end

section

open scoped Pointwise
variable {Q : Type*} [Group Q]

end

section

open scoped Pointwise
variable {S : Type} {T : Type} [Group S] [Group T] [Finite S] (e : S ≃* T)

omit [Finite S] in
theorem congr_conj' (g : S) : MulAut.congr e (MulAut.conj g) = MulAut.conj (e g) := by
  ext t
  simp [MulAut.congr_apply, MulAut.conj_apply]

end

section

open scoped Pointwise
variable {W : Type} [CommGroup W] {z : MulAut W}

end

section

open scoped commutatorElement
open Equiv Equiv.Perm
variable {n : ℕ}

theorem swap_ne_one_n {a b : Fin n} (hab : a ≠ b) : swap a b ≠ 1 := by
  intro h
  have := congrArg (fun f : Perm (Fin n) => f a) h
  simp only [swap_apply_left, Perm.one_apply] at this
  exact hab this.symm

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem conj_conj_of_sq_eq_one {t : H} (ht : t ^ 2 = 1) (x : H) :
    MulAut.conj t (MulAut.conj t x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, ← sq, ht, map_one, MulAut.one_apply]

end

section

open scoped commutatorElement
variable {J : Type} [Group J]

theorem mulAut_mul_conj_eq (σ : MulAut J) (b : J) :
    σ * MulAut.conj b = MulAut.conj (σ b) * σ := by
  ext x
  simp [MulAut.conj_apply]

end

section

open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem exists_apply_ne {g : MulAut W} (hg : g ≠ 1) : ∃ w : W, g w ≠ w := by
  by_contra h
  push Not at h
  exact hg (MulEquiv.ext h)

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem conj_injective_of_center_trivial (hZ : ∀ z : X, (∀ g : X, g * z = z * g) → z = 1) :
    Function.Injective (MulAut.conj : X →* MulAut X) := by
  rw [injective_iff_map_eq_one]
  intro t ht
  apply hZ t
  intro g
  have h2 := congrArg (fun f : MulAut X => f g) ht
  simp only [MulAut.conj_apply, MulAut.one_apply] at h2
  rw [mul_inv_eq_iff_eq_mul] at h2
  exact h2.symm

end

section

open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem conj_comp_conj_eq_id {t : X} (ht2 : t * t = 1) :
    (MulAut.conj t).toMonoidHom.comp (MulAut.conj t).toMonoidHom = MonoidHom.id X := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hti,
    MonoidHom.id_apply]
  calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
    _ = x := by rw [ht2]; simp

end

section

open scoped commutatorElement
variable {Y : Type} [Group Y]

theorem mul_conj_mul_inv (φ : MulAut Y) (a : Y) : φ * MulAut.conj a * φ⁻¹ = MulAut.conj (φ a) := by
  ext y; simp [MulAut.conj_apply]

end

section

open scoped commutatorElement
variable {n : ℕ}

set_option maxRecDepth 400000 in
theorem burnsideF48t_perm_mul_apply (f g : Equiv.Perm (Fin n)) (x : Fin n) : (f * g) x = f (g x) := rfl

end

section

open scoped commutatorElement Pointwise
open Equiv Equiv.Perm
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem th3_swap_commute {a b c d : α} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    swap a b * swap c d = swap c d * swap a b := by
  ext z
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

end

section

variable {C : Type} [Group C] {φ : MulAut C}

theorem phi_pow_mod (hφ3 : φ ^ 3 = 1) (n : ℕ) : φ ^ n = φ ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hφ3, one_pow, one_mul]

end

section

variable {K : Type*} [Group K]

theorem apply_eq_of_commute (hinj : Function.Injective (MulAut.conj : K →* MulAut K))
    {σ : MulAut K} {k : K} (h : σ * MulAut.conj k = MulAut.conj k * σ) : σ k = k := by
  have h1 : MulAut.conj (σ k) = MulAut.conj k := by
    ext y
    have := congrArg (fun φ : MulAut K => φ (σ.symm y)) h
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] at this ⊢
    simpa using this
  exact hinj h1

end

section

variable {L : Type*} {K : Type*} {A : Type*} [Group L] [Group K] [Group A]

theorem exists_act_quot (α : L →* K) (hα : Function.Surjective α) (act : A →* MulAut L)
    (hker : ∀ a : A, ∀ ℓ : L, α (act a ℓ) = 1 ↔ α ℓ = 1) :
    ∃ Ψ : A →* MulAut K, ∀ a ℓ, Ψ a (α ℓ) = α (act a ℓ) := by
  have h1 : ∀ a : A, ∃ ψ : K →* K, ∀ ℓ, ψ (α ℓ) = α (act a ℓ) := by
    intro a
    refine ⟨MonoidHom.liftOfSurjective α hα ⟨α.comp (act a).toMonoidHom, ?_⟩, ?_⟩
    · intro ℓ hℓ
      exact (hker a ℓ).2 hℓ
    · intro ℓ
      exact MonoidHom.liftOfRightInverse_comp_apply α (Function.surjInv hα)
        (Function.rightInverse_surjInv hα) _ ℓ
  choose ψ hψ using h1
  have hψ_mul : ∀ a b : A, ∀ k : K, ψ (a * b) k = ψ a (ψ b k) := by
    intro a b k
    obtain ⟨ℓ, rfl⟩ := hα k
    rw [hψ, hψ, hψ, map_mul]
    rfl
  have hψ_one : ∀ k : K, ψ 1 k = k := by
    intro k
    obtain ⟨ℓ, rfl⟩ := hα k
    rw [hψ]
    simp
  let Ψ0 : A → MulAut K := fun a =>
    { toFun := ψ a
      invFun := ψ a⁻¹
      left_inv := fun k => by rw [← hψ_mul, inv_mul_cancel, hψ_one]
      right_inv := fun k => by rw [← hψ_mul, mul_inv_cancel, hψ_one]
      map_mul' := fun x y => map_mul (ψ a) x y }
  refine ⟨{ toFun := Ψ0
            map_one' := by ext k; exact hψ_one k
            map_mul' := fun a b => by ext k; exact hψ_mul a b k }, hψ⟩

end

section

variable {M : Type*} [CommGroup M]

theorem mulAut_apply_apply_of_mul_self {σ : MulAut M} (hσ : σ * σ = 1) (x : M) : σ (σ x) = x := by
  simpa using congrArg (fun φ : MulAut M => φ x) hσ

end

section

variable {M : Type} {N : Type} [Group M] [Group N]

set_option linter.unusedSectionVars false in
set_option autoImplicit false in
theorem kg_symm_apply (σ : M ≃* N) (β' : MulAut N) (x : M) :
    ((MulAut.congr σ).symm β') x = σ.symm (β' (σ x)) := rfl

end

section

variable {N : Type*} [Group N]

end

section

variable {R : Type} [Group R]

end

section

variable {S : Type*} [Group S]

end

section

variable {U : Type*} [CommGroup U]

end

section

variable {V : Type*} [CommGroup V]

theorem apply_three {α : MulAut V} (hα3 : α ^ 3 = 1) (v : V) : α (α (α v)) = v := by
  have h := congrArg (fun f : MulAut V => f v) hα3
  simpa [pow_succ, MulAut.mul_apply] using h

end

section

variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
theorem eq_one_of_forall {g : MulAut V} (h : ∀ v, g v = v) : g = 1 := MulEquiv.ext h

end

section

variable {W : Type*} [CommGroup W]

theorem apply_apply_of_comm {g h : MulAut W} (hgh : g * h = h * g) (w : W) :
    g (h w) = h (g w) := by
  show (g * h) w = (h * g) w
  rw [hgh]

theorem zpow_apply_eq_of_apply_eq {a : MulAut W} {u : W} (h : a u = u) (k : ℤ) : (a ^ k) u = u := by
  have h1 : a ∈ MulAction.stabilizer (MulAut W) u := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    exact h
  have h2 := (MulAction.stabilizer (MulAut W) u).zpow_mem h1 k
  rwa [MulAction.mem_stabilizer_iff, MulAut.smul_def] at h2

end

section

variable {W : Type*} [CommGroup W] [Finite W] {t : MulAut W} (ht2 : t ^ 2 = 1)

include ht2 in
omit [Finite W] in
theorem inv_t : t⁻¹ = t := by rw [inv_eq_iff_mul_eq_one, ← pow_two, ht2]

end

section

variable {W : Type} [CommGroup W]

theorem fix_comm_elt (hW : ∀ w : W, w ^ 2 = 1) {z : MulAut W} (hz : z * z = 1) (w : W) :
    z (z w * w⁻¹) = z w * w⁻¹ := by
  have hzz : z (z w) = w := by rw [← MulAut.mul_apply, hz, MulAut.one_apply]
  have hinv : ∀ v : W, v⁻¹ = v := fun v => inv_eq_of_mul_eq_one_left (by rw [← sq]; exact hW v)
  rw [map_mul, map_inv, hzz, hinv (z w), hinv w, mul_comm]

theorem pow_apply_comm {a c : MulAut W} (hac : a * c = c * a) (n : ℕ) (w : W) :
    a ((c ^ n) w) = (c ^ n) (a w) := by
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, (Commute.pow_right (show Commute a c from hac) n).eq]

theorem pow_pow_apply (c : MulAut W) (m n : ℕ) (w : W) :
    (c ^ m) ((c ^ n) w) = (c ^ (m + n)) w := by
  rw [← MulAut.mul_apply, ← pow_add]

end

section

variable {W : Type} [CommGroup W] {z : MulAut W}

theorem z_cube_apply (hz3 : z ^ 3 = 1) (w : W) : z (z (z w)) = w := by
  have h := congrArg (fun g : MulAut W => g w) hz3
  simpa [pow_succ, MulAut.mul_apply] using h

end

section

variable {X : Type} [Group X]

theorem pow_pow_apply_comm (α : MulAut X) (s k : ℕ) (x : X) :
    (α ^ s) ((α ^ k) x) = (α ^ k) ((α ^ s) x) := by
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_add, ← pow_add, add_comm]

end

section

variable {Y : Type} [Group Y]

theorem burnsideF429b_conj_mul_conj (g g' : Y) (σ σ' : MulAut Y) :
    MulAut.conj g * σ * (MulAut.conj g' * σ') = MulAut.conj (g * σ g') * (σ * σ') := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, mul_inv_rev, mul_assoc]

theorem burnsideF429b_conj_mul_inv (g : Y) (σ : MulAut Y) :
    (MulAut.conj g * σ)⁻¹ = MulAut.conj (σ⁻¹ g⁻¹) * σ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply, mul_assoc]

end

section

variable {n : ℕ}

theorem bk_inv_apply (w : Equiv.Perm (Fin n)) (x : Fin n) : w⁻¹ (w x) = x := by simp

end

section

theorem ae8b1_cyc_fix {n : ℕ} {i j k x : Fin n} (h1 : x ≠ i) (h2 : x ≠ j) (h3 : x ≠ k) :
    (Equiv.swap i j * Equiv.swap j k) x = x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem apply_eq_of_mul_conj_comm {G : Type*} [Group G]
    (hZ : Function.Injective (MulAut.conj : G →* MulAut G)) {x : G} {g : MulAut G}
    (h : g * MulAut.conj x = MulAut.conj x * g) : g x = x := by
  apply hZ
  have h1 : MulAut.conj (g x) = g * MulAut.conj x * g⁻¹ := by
    ext y
    simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, map_mul, map_inv]
  rw [h1, h, mul_inv_cancel_right]

theorem bmPSL_conj_comp {G H : Type} [Group G] [Group H] (f : G →* H) (y : G) :
    (MulAut.conj (f y)).toMonoidHom.comp f = f.comp (MulAut.conj y).toMonoidHom := by
  ext z
  simp [MulAut.conj_apply, map_mul]

lemma bmstm_conj_inv_conj_apply {G : Type} [Group G] (D A : G) :
    MulAut.conj D⁻¹ (MulAut.conj D A) = A := by
  rw [MulAut.conj_apply, MulAut.conj_apply]
  group

lemma c23a_zpow_pred_apply {W : Type*} [Group W] (τ : MulAut W) (k : ℤ) (u : W) :
    (τ ^ (k - 1)) u = τ⁻¹ ((τ ^ k) u) := by
  have h : k - 1 = (-1 : ℤ) + k := by ring
  rw [h, zpow_add, zpow_neg_one, MulAut.mul_apply]

lemma c23a_zpow_succ_apply {W : Type*} [Group W] (τ : MulAut W) (k : ℤ) (u : W) :
    (τ ^ (k + 1)) u = τ ((τ ^ k) u) := by
  rw [Int.add_comm k 1, zpow_one_add, MulAut.mul_apply]

lemma c2slomqmtv_one_symm_apply {l : ℕ} (b : Fin l) :
    ((1 : Equiv.Perm (Fin l)).symm) b = b := rfl

theorem certificate43_holds :
      ∀ s t : Equiv.Perm (Fin 3),
        (s ≠ 1 ∧ s ^ 2 = 1) → (t ≠ 1 ∧ t ^ 2 = 1) → s ≠ t →
          (s * t) ^ 3 = 1 ∧ s * t ≠ 1 := by
  let : DecidableEq (Equiv.Perm (Fin 3)) := Fintype.decidableEqEquivFintype
  exact by decide

theorem cn_fixed_iff {Q G : Type} [Group Q] [Mul G] (e : Q ≃* G) (α : MulAut Q)
    (σ : MulAut G) (h : ∀ y, σ (e y) = e (α y)) (y : Q) : α y = y ↔ σ (e y) = e y := by
  rw [h]
  exact ⟨fun h' => by rw [h'], fun h' => e.injective h'⟩

theorem commute_mulAut_of_isCyclic (N : Type*) [Group N] [IsCyclic N] (a b : MulAut N) : a * b = b * a := by
  apply (IsCyclic.mulAutMulEquiv N).injective
  rw [map_mul, map_mul, mul_comm]

theorem congr_eq_conj {M : Type} [CommGroup M] (x a : MulAut M) :
    MulAut.congr x a = x * a * x⁻¹ := by
  ext m
  rfl

theorem congr_ne_one {S T : Type} [Group S] [Group T] (e : S ≃* T) {α : MulAut S}
    (hα1 : α ≠ 1) : MulAut.congr e α ≠ 1 :=
  fun h => hα1 ((MulAut.congr e).injective (h.trans (map_one _).symm))

theorem congr_pow_ne_one {S T : Type*} [Group S] [Group T] (e : S ≃* T) {β : MulAut S} {p : ℕ}
    (hβ : β ^ p = 1) (hβ1 : β ≠ 1) :
    MulAut.congr e β ^ p = 1 ∧ MulAut.congr e β ≠ 1 := by
  refine ⟨by rw [← map_pow, hβ, map_one], fun h => hβ1 ?_⟩
  exact (MulAut.congr e).injective (h.trans (map_one _).symm)

theorem congr_symm_comp_congr {V V' : Type*} [Group V] [Group V'] (e : V ≃* V') :
    (MulAut.congr e.symm).toMonoidHom.comp (MulAut.congr e).toMonoidHom =
      MonoidHom.id (MulAut V) := by
  ext x
  simp

theorem conj_apply_conj {P : Type*} [Group P] (c f : MulAut P) (x : P) :
    (c * f * c⁻¹) (c x) = c (f x) := by
  simp [MulAut.mul_apply]

theorem conj_comp_conj_inv {G : Type} [Group G] (g : G) :
    ((MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom) = MonoidHom.id G := by
  ext x; simp [MulAut.conj_apply, mul_assoc]

theorem conj_comp_toMonoidHom {G : Type} [Group G] (a b : G) :
    (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom =
      (MulAut.conj (a * b)).toMonoidHom := by
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

lemma conj_mul_mul_inv_apply {G : Type*} [Group G] (x : G) (α : MulAut G) (y : G) :
    (MulAut.conj x * α * (MulAut.conj x)⁻¹) (x * y * x⁻¹) = x * α y * x⁻¹ := by
  have h1 : (MulAut.conj x : MulAut G)⁻¹ = MulAut.conj x⁻¹ :=
    (map_inv (MulAut.conj : G →* MulAut G) x).symm
  rw [MulAut.mul_apply, MulAut.mul_apply, h1, MulAut.conj_apply, MulAut.conj_apply]
  group

theorem conj_mul_pow_aut {C : Type*} [Group C] (x : C) (T : MulAut C) (n : ℕ) :
    (MulAut.conj x * T) ^ n =
      MulAut.conj (((List.range n).map fun i => (T ^ i) x).prod) * T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hT : T ^ n * MulAut.conj x = MulAut.conj ((T ^ n) x) * T ^ n := by
      ext u
      simp [MulAut.conj_apply, map_mul, map_inv]
    rw [pow_succ, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, map_mul, mul_assoc, ← mul_assoc (T ^ n), hT, pow_succ]
    simp only [mul_assoc]

theorem conjugate_swap {F : Type*} [DecidableEq F] (g : Equiv.Perm F) (a b : F) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]

theorem coordCongr_apply {M N : Type} [Group M] [Group N] (θ : M ≃* N) (φ : MulAut N)
    (f : M) : MulAut.congr θ.symm φ f = θ.symm (φ (θ f)) :=
  rfl

open Equiv Equiv.Perm in
theorem dbl_mul {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    swap a b * swap c d * (swap a c * swap b d) = swap a d * swap b c := by
  ext i
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

theorem eq_conj_of_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) {α : MulAut G}
    {g : H} (h : MulAut.congr e α = MulAut.conj g) : α = MulAut.conj (e.symm g) := by
  refine (MulAut.congr e).injective (h.trans ?_)
  ext y
  simp [MulAut.congr_apply, MulAut.conj_apply]

open Equiv Equiv in
theorem eq_one_of_comm_three :  ∀ σ : Perm (Fin 6),
    σ * (swap 0 1 * swap 1 2) = swap 0 1 * swap 1 2 * σ →
    σ * (swap 3 4 * swap 4 5) = swap 3 4 * swap 4 5 * σ →
    σ * (swap 0 3 * swap 1 4) = swap 0 3 * swap 1 4 * σ → σ = 1  := by
  decide +kernel

theorem exists_conj_of_congr {Y Z : Type*} [Group Y] [Group Z] (e : Y ≃* Z) (α : MulAut Y)
    (h : ∃ z, MulAut.congr e α = MulAut.conj z) : ∃ y, α = MulAut.conj y := by
  obtain ⟨z, hz⟩ := h
  refine ⟨e.symm z, MulEquiv.ext fun y => e.injective ?_⟩
  have h1 : e (α y) = z * e y * z⁻¹ := by
    have := congrArg (fun φ : MulAut Z => φ (e y)) hz
    simpa [MulAut.congr_apply, MulAut.conj_apply] using this
  rw [h1, MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

theorem exists_inner_of_mulEquiv {X X' : Type*} [Group X] [Group X'] (e : X ≃* X')
    (h : ∀ α : MulAut X', ∃ c : X', ∀ x : X', α x = c * x * c⁻¹) (α : MulAut X) :
    ∃ c : X, ∀ x : X, α x = c * x * c⁻¹ := by
  obtain ⟨c, hc⟩ := h (e.symm.trans (α.trans e))
  refine ⟨e.symm c, fun x => ?_⟩
  have := hc (e x)
  apply e.injective
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at this
  simpa using this

theorem fixed_of_conj_image {G : Type*} [Group G] (ψ β : MulAut G) {a : G}
    (h : (ψ * β * ψ⁻¹) a = a) : β (ψ.symm a) = ψ.symm a := by
  have h' : ψ (β (ψ.symm a)) = a := by
    simpa only [MulAut.mul_apply, MulAut.inv_apply] using h
  apply ψ.injective
  rw [h', ψ.apply_symm_apply]

open Equiv Equiv.Perm in
lemma fixesSwapComm {σ : Perm (Fin 10)} {a b : Fin 10}
    (ha : σ a = a) (hb : σ b = b) : σ * swap a b = swap a b * σ := by
  rw [Equiv.mul_swap_eq_swap_mul, ha, hb]

open Equiv in
lemma four_sq :
    (swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7 : Perm (Fin 8)) ^ 2 = 1 := by decide

lemma fzl_apply_pow_three {S : Type} [Group S] (ζ : MulAut S) (hζ3 : ζ ^ 3 = 1) (s : S) :
    ζ (ζ (ζ s)) = s := by
  have h := congrArg (fun f : MulAut S => f s) hζ3
  simpa [pow_succ, MulAut.mul_apply] using h

theorem ggConj_commute_line {R : Type} [Group R] {φ f u : MulAut R}
    (hφ : φ * (u * f * u⁻¹) = (u * f * u⁻¹) * φ) : (u⁻¹ * φ * u) * f = f * (u⁻¹ * φ * u) :=
  calc u⁻¹ * φ * u * f = u⁻¹ * (φ * (u * f * u⁻¹)) * u := by group
    _ = u⁻¹ * ((u * f * u⁻¹) * φ) * u := by rw [hφ]
    _ = f * (u⁻¹ * φ * u) := by group

theorem ggKGLe_lift_conj_mul_inv {L' R : Type} [Group L'] [Group R] {ψ : L' →* R}
    (Λ : R →* MulAut L') {n : L'} {w : R} (hΛn : Λ (ψ n) = MulAut.conj n) (hw : ψ n = w)
    (e : R) : Λ (w * e * w⁻¹) = MulAut.conj n * Λ e * (MulAut.conj n)⁻¹ := by
  have h : Λ w = MulAut.conj n := by rw [← hw, hΛn]
  rw [← h, ← map_mul, ← map_inv, ← map_mul]

theorem ggKGTr_lift_conj_inv_mul {L' R : Type} [Group L'] [Group R] {ψ : L' →* R}
    (Λ : R →* MulAut L') {n : L'} {w : R} (hΛn : Λ (ψ n) = MulAut.conj n) (hw : ψ n = w)
    (e : R) : Λ (w⁻¹ * e * w) = (MulAut.conj n)⁻¹ * Λ e * MulAut.conj n := by
  have h : Λ w = MulAut.conj n := by rw [← hw, hΛn]
  rw [← h, ← map_inv, ← map_mul, ← map_mul]

theorem ggLieY5_conj_inv_comp {G : Type*} [Group G] (g : G) :
    (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id G := by
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    MonoidHom.id_apply]
  group

lemma ggMUP1_swap_overlap {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hcomm : Equiv.swap a b * Equiv.swap c d ≠ Equiv.swap c d * Equiv.swap a b) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra h
  push Not at h
  obtain ⟨hac, had, hbc, hbd⟩ := h
  apply hcomm
  apply Equiv.Perm.Disjoint.commute
  rw [Equiv.Perm.disjoint_iff_eq_or_eq]
  intro x
  by_cases hxa : x = a
  · subst hxa
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne hac had)
  by_cases hxb : x = b
  · subst hxb
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne hbc hbd)
  by_cases hxc : x = c
  · subst hxc
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm)
  by_cases hxd : x = d
  · subst hxd
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne hxa hxb)

theorem ggOmW6dA_conj_conj {X : Type} [Group X] (τ : MulAut X) (y : X) :
    τ⁻¹ * MulAut.conj y * τ = MulAut.conj (τ⁻¹ y) := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.inv_apply_self]

theorem ggQ2gk_perm4 : ∀ π : Equiv.Perm (Fin 4), π 0 = 0 → π 1 = 1 →
    π = 1 ∨ π = Equiv.swap (2 : Fin 4) 3 := by
  decide

theorem ggTwE6BigT_congr_symm_apply_symm {C R : Type*} [Group C] [Group R] (e : C ≃* R)
    (b : MulAut R) (m : R) :
    (MulAut.congr e).symm b (e.symm m) = e.symm (b m) := by
  rw [MulAut.congr_symm_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]

theorem induced_pow {L' R : Type*} [Group L'] [Group R] (ψ : L' →* R) {a : MulAut L'}
    {φ : MulAut R} (h : ∀ l, φ (ψ l) = ψ (a l)) (n : ℕ) :
    ∀ l, (φ ^ n) (ψ l) = ψ ((a ^ n) l) := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, h, ih]

lemma kgLangReeAsmAux_pow_apply (Γ : Type*) [Group Γ] (e : MulAut Γ) (n : ℕ) :
    ∀ x : Γ, ((e ^ n : MulAut Γ) : Γ → Γ) x = e^[n] x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

theorem kgLangS1EExcAux_prod_range_three {K : Type} [Group K] (ξ : MulAut K) (e : K)
    (hξe : ξ e = e) (he : e ^ 3 = 1) :
    ((List.range 3).map fun i => (ξ ^ i) e).prod = 1 := by
  have hpow : ∀ i : ℕ, (ξ ^ i) e = e := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, MulAut.mul_apply, hξe, ih]
  have hlist : (List.range 3).map (fun i => (ξ ^ i) e) = [e, e, e] := by
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, hpow 0, hpow 1, hpow 2]
  rw [hlist]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  have h3 : e * (e * e) = e ^ 3 := by rw [pow_succ, pow_succ, pow_one, mul_assoc]
  rw [h3, he]

theorem kgMap_conj_eq {M N : Type} [Group M] [Group N] (φ : M →* N) (x y : M) :
    φ (MulAut.conj x y) = MulAut.conj (φ x) (φ y) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

lemma l05nK42d_swap3 {α : Type} [DecidableEq α] {i j k : α}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (Equiv.swap i j * Equiv.swap j k) ^ 3 = 1 := by
  ext m
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq]
  by_cases hmi : m = i
  · subst hmi
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne,
      hij, hik, Ne.symm hjk, Ne.symm hik]
  by_cases hmj : m = j
  · subst hmj
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne,
      hij, hik, Ne.symm hjk, Ne.symm hik]
  by_cases hmk : m = k
  · subst hmk
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne,
      hij, hik, Ne.symm hjk, Ne.symm hik]
  · simp [Equiv.swap_apply_of_ne_of_ne,
      hmi, hmj, hmk]

theorem mulAutConj_conjAut {G : Type*} [Group G] (β : MulAut G) (m : G) :
    (MulAut.conj β : MulAut (MulAut G)) (MulAut.conj m) = MulAut.conj (β m) := by
  ext x
  simp only [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv]
  simp

theorem mulAut_congr_inv_apply {P : Type} [Group P] (β : MulAut P) (e : MulAut P) :
    MulAut.congr β⁻¹ e = β⁻¹ * e * β := by
  rfl

theorem mulAut_pow_apply_succ {V : Type*} [Group V] (x : MulAut V) (n : ℕ) (v : V) :
    (x ^ (n + 1)) v = x ((x ^ n) v) := by
  rw [pow_succ', MulAut.mul_apply]

theorem mulEquiv_conj_apply {M N : Type} [Group M] [Group N] (e : M ≃* N) (x y : M) :
    e (MulAut.conj x y) = MulAut.conj (e x) (e y) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem mul_swap_of_fix {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n} (ha : σ a = a)
    (hb : σ b = b) : σ * Equiv.swap a b = Equiv.swap a b * σ := by
  have h := Equiv.swap_apply_apply σ a b
  rw [ha, hb] at h
  calc σ * Equiv.swap a b = (σ * Equiv.swap a b * σ⁻¹) * σ := by group
    _ = Equiv.swap a b * σ := by rw [← h]

theorem perm_comm_of_fix_of_supp {Ω₀ : Set (Fin 13)} {a b : Equiv.Perm (Fin 13)}
    (ha : ∀ j ∈ Ω₀, a j = j) (hb : ∀ j, j ∉ Ω₀ → b j = j) : a * b = b * a := by
  refine Equiv.ext fun p => ?_
  by_cases hp : p ∈ Ω₀
  · have hbp : b p ∈ Ω₀ := by
      by_contra h
      have hbpp : b p = p := b.injective (hb _ h)
      apply h
      rw [hbpp]
      exact hp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha _ hp, ha _ hbp]
  · have hap : a p ∉ Ω₀ := by
      intro h
      have happ : a p = p := a.injective (ha _ h)
      exact hp (happ ▸ h)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb _ hp, hb _ hap]

open Equiv in
theorem perm_five_conj_two : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    (swap a b * swap c d) ^ 3 = 1 → swap a b * swap c d ≠ 1 →
      ∃ π : Perm (Fin 5), π * swap 0 1 * π⁻¹ = swap a b ∧ π * swap 1 2 * π⁻¹ = swap c d := by
  decide +kernel

open Equiv in
theorem perm_five_cycle : ∀ π : Perm (Fin 5), π ^ 5 = 1 → π = 1 ∨
    ∃ a, π a ≠ a ∧ π (π a) ≠ a ∧ π (π (π a)) ≠ a := by
  decide +kernel

open scoped Pointwise commutatorElement in
set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem perm_five_no_independent_triple : ∀ a : Equiv.Perm (Fin 5), a * a = 1 → a ≠ 1 →
    ∀ b : Equiv.Perm (Fin 5), b * b = 1 → b ≠ a → b ≠ 1 → a * b = b * a →
    ∀ c : Equiv.Perm (Fin 5), c * c = 1 → c ≠ 1 → c ≠ a → c ≠ b → c ≠ a * b →
      a * c = c * a → b * c = c * b → False := by
  decide +kernel

open Equiv in
theorem perm_four_conj_two : ∀ t₁ t₂ : Perm (Fin 4),
    (t₁ * t₁ = 1 ∧ t₁ ≠ 1 ∧ t₂ * t₂ = 1 ∧ t₂ ≠ 1 ∧ (t₁ * t₂) ^ 3 = 1 ∧ t₁ * t₂ ≠ 1) →
      ∃ π : Perm (Fin 4), π * swap 0 1 * π⁻¹ = t₁ ∧ π * swap 1 2 * π⁻¹ = t₂ := by
  decide +kernel

theorem perm_inv_apply_castSucc {m : ℕ} {σ' : Equiv.Perm (Fin m)}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : ∀ i, σ (Fin.castSucc i) = Fin.castSucc (σ' i))
    (a : Fin m) : σ⁻¹ (Fin.castSucc a) = Fin.castSucc (σ'⁻¹ a) := by
  show σ.symm (Fin.castSucc a) = Fin.castSucc (σ'.symm a)
  rw [Equiv.symm_apply_eq, hσ (σ'.symm a), Equiv.apply_symm_apply]

theorem perm_three_cube_of_comm :
    ∀ κ c : Equiv.Perm (Fin 3), c ^ 3 = 1 → c ≠ 1 → κ * c = c * κ → κ ^ 3 = 1 := by
  decide

theorem perm_three_inv_eq :
    ∀ s t : Equiv.Perm (Fin 3), s * s = 1 → t * t = 1 → (s * t) * (s * t) = 1 →
      s = 1 ∨ t = 1 ∨ s = t := by
  decide

theorem perm_three_involution :
    ∀ a : Equiv.Perm (Fin 3), a * a = 1 → a ≠ 1 →
      a = Equiv.swap 0 1 ∨ a = Equiv.swap 0 2 ∨ a = Equiv.swap 1 2 := by
  decide

theorem pow_apply_comp_eq {L' R : Type} [Group L'] [Group R] {ψ : L' →* R} {φ : MulAut R}
    {a : MulAut L'} (h : ∀ l, φ (ψ l) = ψ (a l)) (k : ℕ) (l : L') :
    (φ ^ k) (ψ l) = ψ ((a ^ k) l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, h]

theorem pow_apply_of_intertwine {X Y : Type*} [Group X] [Group Y] (θ : X → Y)
    (ψ : MulAut X) (φ : MulAut Y) (h : ∀ x, θ (ψ x) = φ (θ x)) (n : ℕ) (x : X) :
    θ ((ψ ^ n) x) = (φ ^ n) (θ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih, h]

lemma pow_apply_pres {A : Type*} [Group A] {α : MulAut (A × A)} {f₁ f₂ : MulAut A}
    (hf : ∀ a b : A, α (a, b) = (f₁ a, f₂ b)) :
    ∀ n : ℕ, ∀ a b : A, (α ^ n) (a, b) = ((f₁ ^ n) a, (f₂ ^ n) b) := by
  intro n
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
      intro a b
      simp only [pow_succ, MulAut.mul_apply, hf, ih]

lemma qTwoLMDivStab_threeCycle_left {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (_hjk : j ≠ k) (hik : i ≠ k) :
    (Equiv.swap i j * Equiv.swap j k) i = j := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]

theorem rckConj_conj_mul {G : Type*} [Group G] (a b : G) :
    (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom =
      (MulAut.conj (a * b)).toMonoidHom := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem s16c15t_perm_fin_three_centralizer_cube :
    ∀ g h : Equiv.Perm (Fin 3), g ^ 3 = 1 → g ≠ 1 → h * g = g * h → h ^ 3 = 1 := by
  decide

theorem s16h_perm_fin3_pow_six :
    ∀ σ : Equiv.Perm (Fin 3), σ ^ 6 = 1 → σ ^ 3 = 1 ∨ σ ^ 2 = 1 := by
  decide +kernel

lemma s16t_w3_conj_apply {W : Type} [CommGroup W] (x l : MulAut W) (w : W) :
    (x * l * x⁻¹) (x w) = x (l w) := by
  simp [MulAut.mul_apply]

open Equiv in
theorem s5_elemAbelian_rank : ∀ γ : Perm (Fin 5), γ * γ = 1 → ∀ δ : Perm (Fin 5),
    δ * δ = 1 → γ * δ = δ * γ → ∀ ε : Perm (Fin 5), ε * ε = 1 → γ * ε = ε * γ →
    δ * ε = ε * δ → γ = 1 ∨ δ = 1 ∨ δ = γ ∨ ε = 1 ∨ ε = γ ∨ ε = δ ∨ ε = γ * δ := by
  decide +kernel

open Equiv Equiv in
theorem swap01_ne_one :  swap (0 : Fin 5) 1 ≠ 1  := by
  decide +kernel

open Equiv Equiv in
theorem swap23_ne_one :  swap (2 : Fin 5) 3 ≠ 1  := by
  decide +kernel

theorem swap_comm_cases' :  ∀ (p q : Fin 6) (σ : Equiv.Perm (Fin 6)), p ≠ q →
    σ * Equiv.swap p q = Equiv.swap p q * σ → (σ p = p ∧ σ q = q) ∨ (σ p = q ∧ σ q = p)  := by
  intro p q σ hpq h
  have hp : σ q = Equiv.swap p q (σ p) := by
    have h' := DFunLike.congr_fun h p
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h'
  rcases eq_or_ne (σ p) p with h1 | h1
  · exact Or.inl ⟨h1, by rw [hp, h1, Equiv.swap_apply_left]⟩
  · rcases eq_or_ne (σ p) q with h2 | h2
    · exact Or.inr ⟨h2, by rw [hp, h2, Equiv.swap_apply_right]⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hp
      exact absurd (σ.injective hp).symm hpq

open Equiv in
theorem three_cycle_inv_apply {i j k : Fin 7} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Fin 7) :
    ((swap i j * swap j k)⁻¹ : Perm (Fin 7)) p =
      if p = i then k else if p = j then i else if p = k then j else p := by
  rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

open Equiv in
lemma two_two_sq : (swap 0 1 * swap 2 3 : Perm (Fin 8)) ^ 2 = 1 := by decide

open Equiv Equiv in
theorem y_normalizes_2 : (swap 3 4 : Perm (Fin 6)) * swap 0 1 = swap 0 1 * swap 3 4 := by
  decide +kernel

section

open Equiv
variable {n : ℕ}

theorem inv_pow_closed {X : Perm (Fin n) → Prop} {x : Perm (Fin n)}
    (h : ∀ σ, X σ → X (x * σ)) : ∀ σ, X σ → X (x⁻¹ * σ) := by
  intro σ hσ
  have hpow : ∀ m : ℕ, X (x ^ m * σ) := by
    intro m
    induction m with
    | zero => rwa [pow_zero, one_mul]
    | succ m ihm =>
      rw [pow_succ', mul_assoc]
      exact h _ ihm
  have e : x⁻¹ = x ^ (orderOf x - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos x),
      pow_orderOf_eq_one]
  rw [e]
  exact hpow _

end

section

open Equiv Equiv.Perm
variable {n : ℕ}

end

section

open Equiv Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem swap_mul_swap_eq_mul {x u v w : α} (hxu : x ≠ u) (hxv : x ≠ v) :
    swap u v * swap v w = swap x u * swap u v * (swap x v * swap v w) := by
  have h : swap x v = swap u v * swap x u * swap u v := by
    rw [swap_mul_swap_mul_swap hxu hxv, swap_comm]
  rw [h]
  simp only [mul_assoc, swap_mul_self_mul]

end

section

open Equiv Equiv.Perm
variable {β : Type*} [DecidableEq β]

theorem eq_one_or_eq_swap {p q : β} (hpq : p ≠ q) {f : Perm β}
    (hf : ∀ x, x ≠ p → x ≠ q → f x = x) : f = 1 ∨ f = swap p q := by
  have hfp : f p = p ∨ f p = q := by
    by_contra hcon
    push Not at hcon
    exact hcon.1 (f.injective (hf (f p) hcon.1 hcon.2))
  have hfq : f q = p ∨ f q = q := by
    by_contra hcon
    push Not at hcon
    exact hcon.2 (f.injective (hf (f q) hcon.1 hcon.2))
  rcases hfp with h1 | h1
  · have h2 : f q = q := by
      rcases hfq with h2 | h2
      · exact absurd (f.injective (h2.trans h1.symm)) (Ne.symm hpq)
      · exact h2
    left
    ext x
    by_cases hxp : x = p
    · subst hxp; simpa using h1
    · by_cases hxq : x = q
      · subst hxq; simpa using h2
      · simpa using hf x hxp hxq
  · have h2 : f q = p := by
      rcases hfq with h2 | h2
      · exact h2
      · exact absurd (f.injective (h2.trans h1.symm)) (Ne.symm hpq)
    right
    ext x
    by_cases hxp : x = p
    · subst hxp; simpa using h1
    · by_cases hxq : x = q
      · subst hxq; simpa using h2
      · rw [swap_apply_of_ne_of_ne hxp hxq]
        exact hf x hxp hxq

end

section

open Subgroup
variable {P : Type*} [Group P]

end

section

open Subgroup
variable {V : Type*} [CommGroup V]

theorem aut_psi_sq (hV : ∀ v : V, v ^ 2 = 1) (t : MulAut V) (w : V) :
    t (t w * w⁻¹) * (t w * w⁻¹)⁻¹ = (t ^ 2) w * w⁻¹ := by
  have hinv : ∀ v : V, v⁻¹ = v := fun v => inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hV v)
  simp only [hinv, map_mul, pow_two, MulAut.mul_apply]
  have h1 : t w * t w = 1 := by rw [← pow_two]; exact hV _
  calc t (t w) * t w * (t w * w) = t (t w) * (t w * t w) * w := by
        simp only [mul_assoc]
    _ = t (t w) * w := by rw [h1, mul_one]

end

section

open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem s16t3_toMonoidHom_one : (1 : MulAut W).toMonoidHom = MonoidHom.id W := rfl

end

section

open scoped commutatorElement
open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α]

theorem swap_swap_sq {a b c d : α} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : (swap a b * swap c d) * (swap a b * swap c d) = 1 := by
  ext i
  simp only [Perm.mul_apply, swap_apply_def, Perm.one_apply]
  grind

end

section

open scoped commutatorElement
open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α}

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

end

section

open scoped commutatorElement
variable {V : Type} [CommGroup V]

theorem inv_apply_of_apply_eq {g : MulAut V} {u : V} (h : g u = u) : g⁻¹ u = u := by
  have := MulAut.inv_apply_self V g u
  rwa [h] at this

end

section

variable {G : Type*} [Group G] {G' : Type*} [Group G']

theorem automorphismTransport_symm_apply (e : G ≃* G') (α' : MulAut G') (g : G) :
    (MulAut.congr e).symm α' g = e.symm (α' (e g)) := rfl

end

section

variable {L : Type*} [Group L] {M : Type*} [Group M]

end

section

variable {S : Type} [Group S]

theorem conj_apply_map (β x : MulAut S) (a : S) : (β * x * β⁻¹) (β a) = β (x a) := by
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]

end

section

variable {U : Type} [CommGroup U] [Finite U]

omit [Finite U] in
theorem mulAut_inv_apply_apply (g : MulAut U) (u : U) : g⁻¹ (g u) = u := by
  simp

end

section

variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
theorem apply_apply_of_sq {u : MulAut V} (hu2 : u ^ 2 = 1) (v : V) : u (u v) = v := by
  rw [← MulAut.mul_apply, ← pow_two, hu2]
  rfl

end

section

variable {V : Type} [CommGroup V]

theorem l3Pair_conj_apply (τ a : MulAut V) (v : V) :
    ((MulAut.conj τ).toMonoidHom a) v = τ (a (τ⁻¹ v)) := by
  simp [MulAut.conj_apply]

end

section

variable {W : Type} [CommGroup W]

end

end

end CFSG

end

namespace CFSG.Quasithin.H13.Sec53F.BA
variable {Y : Type} [Group Y]

public theorem comm_conj_aut_gen (β : MulAut Y) (h : Y) :
    MulAut.conj h * β * (MulAut.conj h)⁻¹ * β⁻¹ = MulAut.conj (h * (β h)⁻¹) := by
  have e2 : β * (MulAut.conj h)⁻¹ * β⁻¹ = MulAut.conj (β h)⁻¹ := by
    rw [← map_inv (MulAut.conj : Y →* MulAut Y) h, mul_conj_mul_inv, map_inv β h]
  rw [mul_assoc, mul_assoc, ← mul_assoc β, e2, ← map_mul]

end CFSG.Quasithin.H13.Sec53F.BA

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public lemma c23a_zpow_mul_inv_mem {W : Type*} [CommGroup W] (τ : MulAut W)
    (C' : Subgroup W) (hB1 : ∀ u : W, τ u * u⁻¹ ∈ C')
    (hB2 : ∀ u : W, τ⁻¹ u * u⁻¹ ∈ C') (k : ℤ) (u : W) :
    (τ ^ k) u * u⁻¹ ∈ C' := by
  induction k using Int.induction_on with
  | zero =>
      have h : (τ ^ (0 : ℤ)) u * u⁻¹ = 1 := by simp
      rw [h]
      exact C'.one_mem
  | succ i ih =>
      rw [c23a_zpow_succ_apply]
      rw [show τ ((τ ^ (i : ℤ)) u) * u⁻¹ =
          (τ ((τ ^ (i : ℤ)) u) * ((τ ^ (i : ℤ)) u)⁻¹) *
            (((τ ^ (i : ℤ)) u) * u⁻¹) from by group]
      exact C'.mul_mem (hB1 _) ih
  | pred i ih =>
      rw [c23a_zpow_pred_apply]
      rw [show τ⁻¹ ((τ ^ (-(i : ℤ))) u) * u⁻¹ =
          (τ⁻¹ ((τ ^ (-(i : ℤ))) u) * ((τ ^ (-(i : ℤ))) u)⁻¹) *
            (((τ ^ (-(i : ℤ))) u) * u⁻¹) from by group]
      exact C'.mul_mem (hB2 _) ih

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GH74.Generic.S1
open Subgroup
open scoped commutatorElement

public theorem kl5_commute_of_perfect_of_commutator_mem_center {G : Type*} [Group G] {P : Subgroup G}
    (hP : ⁅P, P⁆ = P) {x : G} (hx : ∀ y ∈ P, ⁅x, y⁆ ∈ Subgroup.center G) :
    ∀ y ∈ P, x * y = y * x := by
  classical
  set N := Subgroup.center G with hN
  set X := Subgroup.zpowers x with hX
  have hXP : ⁅X, P⁆ ≤ N := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg₁
    have h1 : ⁅QuotientGroup.mk' N x, QuotientGroup.mk' N g₂⁆ = 1 := by
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).2 (hx g₂ hg₂)
    have h2 : Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N g₂) :=
      commutatorElement_eq_one_iff_commute.1 h1
    have h3 : ⁅QuotientGroup.mk' N (x ^ k), QuotientGroup.mk' N g₂⁆ = 1 := by
      rw [map_zpow]
      exact commutatorElement_eq_one_iff_commute.2 (h2.zpow_left k)
    rw [← map_commutatorElement] at h3
    exact (QuotientGroup.eq_one_iff _).1 h3
  have h2 : ⁅⁅X, P⁆, P⁆ = ⊥ := by
    rw [eq_bot_iff]
    calc ⁅⁅X, P⁆, P⁆ ≤ ⁅N, P⁆ := Subgroup.commutator_mono hXP le_rfl
      _ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.2 (Subgroup.center_le_centralizer _)
      _ ≤ ⊥ := le_rfl
  have h3 : ⁅⁅P, X⁆, P⁆ = ⊥ := by rw [Subgroup.commutator_comm P X]; exact h2
  have h4 : ⁅⁅P, P⁆, X⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h3 h2
  rw [hP] at h4
  intro y hy
  have h5 : y ∈ Subgroup.centralizer (X : Set G) := Subgroup.commutator_eq_bot_iff_le_centralizer.1 h4 hy
  exact Subgroup.mem_centralizer_iff.1 h5 x (Subgroup.mem_zpowers x)

end CFSG.GH74.Generic.S1

namespace CFSG.RankThree.PartOne.FIS.PermFacts

public theorem fin_three_cases (a b x c : Fin 3) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    c = a ∨ c = b ∨ c = x := by
  revert a b x c
  decide

end CFSG.RankThree.PartOne.FIS.PermFacts

namespace CFSG.Quasithin.H13.L32A.HeisMod
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_e3_CycTwo_mul_z_mul {c : MulAut W} (hc3 : c ^ 3 = 1) (hfpf : ∀ w : W, c w = w → w = 1) (w : W) :
    w * c w * c (c w) = 1 := by
  apply hfpf
  rw [map_mul, map_mul, z_cube_apply hc3 w]
  rw [mul_comm (c w * c (c w)) w, mul_assoc]

end CFSG.Quasithin.H13.L32A.HeisMod

namespace CFSG.ASVolI

public theorem burnsideAut_map_conj_map_conj {S : Type*} [Group S] (U : Subgroup S) (φ : MulAut S) :
    (U.map (MulAut.conj : S →* MulAut S)).map (MulAut.conj φ).toMonoidHom =
      (U.map φ.toMonoidHom).map (MulAut.conj : S →* MulAut S) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext y : 1
  exact Fischer.mul_conj_mul_inv φ y

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.SymplecticFourStandard.FieldInvolution
variable {X : Type*} [Group X]

public theorem conj_mul_sq (σ : MulAut X) (j : X) :
    (MulAut.conj j * σ) ^ 2 = MulAut.conj (j * σ j) * σ ^ 2 := by
  rw [pow_two, pow_two, mul_assoc, ← mul_assoc σ, aut_mul_conj, map_mul]
  simp only [mul_assoc]

end CFSG.LocalAnalysis.SymplecticFourStandard.FieldInvolution

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public lemma s16e_d5_orbit_exhaust {W : Type} [CommGroup W] {Z : Subgroup W}
    (hZ : Nat.card ↥Z = 4) {ξ : MulAut W} (hξ : ξ ^ 3 = 1)
    (hξZ : ∀ z ∈ Z, ξ z ∈ Z) (hfix : ∀ z ∈ Z, ξ z = z → z = 1)
    {z₀ : W} (hz₀ : z₀ ∈ Z) (hz₀1 : z₀ ≠ 1) :
    ∀ z ∈ Z, z = 1 ∨ z = z₀ ∨ z = ξ z₀ ∨ z = ξ (ξ z₀) := by
  have hz₁Z : ξ z₀ ∈ Z := hξZ z₀ hz₀
  have hz₂Z : ξ (ξ z₀) ∈ Z := hξZ (ξ z₀) hz₁Z
  have h1z₀ : (1 : W) ≠ z₀ := fun h => hz₀1 h.symm
  have h1z₁ : (1 : W) ≠ ξ z₀ := by
    intro h
    exact hz₀1 (ξ.injective (by rw [h.symm, map_one]))
  have h1z₂ : (1 : W) ≠ ξ (ξ z₀) := by
    intro h
    have h2 : ξ z₀ = 1 := ξ.injective (by rw [h.symm, map_one])
    exact hz₀1 (ξ.injective (by rw [h2, map_one]))
  have hz₀z₁ : z₀ ≠ ξ z₀ := fun h => hz₀1 (hfix z₀ hz₀ h.symm)
  have hz₀z₂ : z₀ ≠ ξ (ξ z₀) := by
    intro h
    have h3 : ξ (ξ (ξ z₀)) = ξ z₀ := (congrArg ξ h).symm
    rw [aut_cube_apply hξ z₀] at h3
    exact hz₀z₁ h3
  have hz₁z₂ : ξ z₀ ≠ ξ (ξ z₀) := fun h => hz₀z₁ (ξ.injective h)
  have hnot1 : (1 : W) ∉ ({z₀, ξ z₀, ξ (ξ z₀)} : Set W) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1z₀, h1z₁, h1z₂⟩
  have hnot2 : z₀ ∉ ({ξ z₀, ξ (ξ z₀)} : Set W) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hz₀z₁, hz₀z₂⟩
  have hnot3 : ξ z₀ ∉ ({ξ (ξ z₀)} : Set W) := by
    simpa using hz₁z₂
  have hS : ({1, z₀, ξ z₀, ξ (ξ z₀)} : Set W).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (s := ({z₀, ξ z₀, ξ (ξ z₀)} : Set W)) hnot1,
      Set.ncard_insert_of_notMem (s := ({ξ z₀, ξ (ξ z₀)} : Set W)) hnot2,
      Set.ncard_insert_of_notMem (s := ({ξ (ξ z₀)} : Set W)) hnot3, Set.ncard_singleton]
  have hZc : (Z : Set W).ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact hZ
  intro z hz
  by_contra hmem
  have hz4 : z ∉ ({1, z₀, ξ z₀, ξ (ξ z₀)} : Set W) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hins : (insert z ({1, z₀, ξ z₀, ξ (ξ z₀)} : Set W)).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem hz4, hS]
  have hsub : insert z ({1, z₀, ξ z₀, ξ (ξ z₀)} : Set W) ⊆ (Z : Set W) := by
    intro x hx
    rw [Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact hz
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Z.one_mem
      · exact hz₀
      · exact hz₁Z
      · exact hz₂Z
  have : Finite (Z : Set W) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_coe_set_eq, hZc]; decide)
  have hle := Set.ncard_le_ncard hsub
  rw [hins, hZc] at hle
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.ASVolI
variable {Y : Type} [Group Y]

public theorem burnsideF429a_conj_mul_pow {H : Subgroup Y} {F : Subgroup (MulAut Y)}
    (hFH : ∀ σ ∈ F, ∀ h ∈ H, σ h ∈ H) {h : Y} (hh : h ∈ H) {σ : MulAut Y} (hσ : σ ∈ F) :
    ∀ n : ℕ, ∃ N ∈ H, (MulAut.conj h * σ) ^ n = MulAut.conj N * σ ^ n := by
  intro n
  induction n with
  | zero => exact ⟨1, H.one_mem, by rw [pow_zero, pow_zero, map_one, one_mul]⟩
  | succ n ih =>
    obtain ⟨N, hN, e⟩ := ih
    refine ⟨N * (σ ^ n) h, H.mul_mem hN (hFH _ (F.pow_mem hσ n) h hh), ?_⟩
    rw [pow_succ, e, burnsideF429b_conj_mul_conj, ← pow_succ]

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem nine3_disjoint_of_swap_commute {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : Equiv.swap a b ≠ Equiv.swap c d)
    (hc : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have key : ∀ {x y z : α}, x ≠ y → x ≠ z → Equiv.swap x y ≠ Equiv.swap x z →
      Equiv.swap x y * Equiv.swap x z ≠ Equiv.swap x z * Equiv.swap x y :=
    fun hxy hxz hne' => swap_mul_swap_ne hxy hxz fun h => hne' (by rw [h])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact key hab hcd hne hc
  · rintro rfl
    rw [Equiv.swap_comm c] at hne hc
    exact key hab (Ne.symm hcd) hne hc
  · rintro rfl
    rw [Equiv.swap_comm a] at hne hc
    exact key (Ne.symm hab) hcd hne hc
  · rintro rfl
    rw [Equiv.swap_comm a, Equiv.swap_comm c] at hne hc
    exact key (Ne.symm hab) (Ne.symm hcd) hne hc

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.H13.U3

public theorem perm3_cube_of_odd {π : Equiv.Perm (Fin 3)} {m : ℕ} (hm : Odd m) (h : π ^ m = 1) :
    π ^ 3 = 1 := by
  rcases perm3_sq_or_cube π with h2 | h3
  · have hcop : Nat.Coprime (orderOf π) m :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h2) (Nat.coprime_two_left.2 hm)
    have h1 : orderOf π = 1 := Nat.Coprime.eq_one_of_dvd hcop (orderOf_dvd_of_pow_eq_one h)
    rw [orderOf_eq_one_iff.1 h1, one_pow]
  · exact h3

end CFSG.Quasithin.H13.U3

namespace CFSG.StandardType

public lemma ggPhanNSAPairAux_share3 {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hcomm : Equiv.swap a b * Equiv.swap c d ≠ Equiv.swap c d * Equiv.swap a b) :
    ∃ x y z : Fin n, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ({a, b} : Finset (Fin n)) = {x, y} ∧ ({c, d} : Finset (Fin n)) = {y, z} := by
  have hne : Equiv.swap a b ≠ Equiv.swap c d := fun h => hcomm (by rw [h])
  rcases ggMUP1_swap_overlap hab hcd hcomm with hac | had | hbc | hbd
  · refine ⟨b, a, d, hab.symm, ?_, ?_, Finset.pair_comm a b, ?_⟩
    · intro h; exact hcd (hac.symm.trans h)
    · intro h; exact hne (by rw [hac, h])
    · rw [hac]
  · refine ⟨b, a, c, hab.symm, ?_, ?_, Finset.pair_comm a b, ?_⟩
    · intro h; exact hcd (h.symm.trans had)
    · intro h; exact hne (by rw [had, h, Equiv.swap_comm])
    · rw [had, Finset.pair_comm]
  · refine ⟨a, b, d, hab, ?_, ?_, rfl, ?_⟩
    · intro h; exact hcd (hbc.symm.trans h)
    · intro h; exact hne (by rw [hbc, h, Equiv.swap_comm])
    · rw [hbc, Finset.pair_comm]
  · refine ⟨a, b, c, hab, ?_, ?_, rfl, ?_⟩
    · intro h; exact hcd (h.symm.trans hbd)
    · intro h; exact hne (by rw [hbd, h])
    · rw [hbd, Finset.pair_comm]

end CFSG.StandardType

namespace CFSG.SeitzReduction.SymplecticPilot
variable {P : Type*} [Group P]

public theorem commute_conj_of_apply_eq {β : MulAut P} {y : P} (h : β y = y) :
    Commute β (MulAut.conj y) := by
  change β * MulAut.conj y = MulAut.conj y * β
  rw [aut_mul_conj, h]

end CFSG.SeitzReduction.SymplecticPilot

namespace CFSG.ASVolI

public theorem burnsideAut_mem_normalizer_map_conj {S : Type*} [Group S] {U : Subgroup S} {φ : MulAut S}
    (hφ : U.map φ.toMonoidHom = U) :
    φ ∈ Subgroup.normalizer ((U.map (MulAut.conj : S →* MulAut S) : Subgroup (MulAut S)) :
      Set (MulAut S)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change Subgroup.map (MulAut.conj φ).toMonoidHom _ = _
  rw [burnsideAut_map_conj_map_conj, hφ]

end CFSG.ASVolI

namespace CFSG.OddStandard.SmallF3.Omega.C10

public lemma two_mul_card_le {S : Type} [Group S] [Finite S] {U V : Subgroup S} (hUV : U ≤ V)
    (hne : U ≠ V) : 2 * Nat.card U ≤ Nat.card V := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hUV
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hposV : 0 < Nat.card V := Nat.card_pos
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (Subgroup.eq_of_le_of_card_ge hUV (le_of_eq (by rw [hk, mul_one])))
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  have hk2 : 2 ≤ k := by omega
  rw [hk, mul_comm]
  exact Nat.mul_le_mul_left _ hk2

end CFSG.OddStandard.SmallF3.Omega.C10
