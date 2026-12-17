module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.DFinsupp`

Lemmas about notions from `Mathlib.LinearAlgebra.DFinsupp` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pow_apply_of_mem_fixSub {y : V ≃ₗ[K] V} {w : V} (hw : y w = w) (s : ℕ) :
    (y ^ s) w = w := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pow_succ, mul_apply_eq_comp, hw, ih]

end

section

open scoped Pointwise
variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem bf_map_map (Bf : LinearMap.BilinForm K E) (Qf : E → K)
    (hQadd : ∀ e f : E, Qf (e + f) = Qf e + Qf f + Bf e f) (h : E ≃ₗ[K] E)
    (hh : ∀ e, Qf (h e) = Qf e) (x y : E) : Bf (h x) (h y) = Bf x y := by
  have e1 := hQadd (h x) (h y)
  rw [← map_add, hh, hh, hh] at e1
  linear_combination hQadd x y - e1

end

section

open scoped Pointwise
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem lh_app_inv (X : V ≃ₗ[K] V) (w : V) : X (X⁻¹ w) = w := X.apply_symm_apply w

end

section

theorem add_add_eq_zero_of_fpf {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {z : V ≃ₗ[F] V} (hz : z ^ 3 = 1) (hfix : ∀ v, z v = v → v = 0) (v : V) :
    z (z v) + z v + v = 0 := by
  have hz3 : z (z (z v)) = v := by
    have h := LinearEquiv.congr_fun hz v
    simpa [pow_succ, mul_apply_eq_comp] using h
  apply hfix
  rw [map_add, map_add, hz3]
  abel

theorem eq_one_of_chain4 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : (2 : F) = 0)
    {g : V ≃ₗ[F] V} (hg : g ^ 3 = 1) {U₁ U₂ : Submodule F V} (h₁ : ∀ v ∈ U₁, g v = v)
    (h₂ : ∀ v ∈ U₂, g v - v ∈ U₁) (h₃ : ∀ v, g v - v ∈ U₂) : g = 1 := by
  have h2 : ∀ x : V, x + x = 0 := fun x => by rw [← two_smul F x, hF, zero_smul]
  have hneg : ∀ x : V, -x = x := fun x => by rw [neg_eq_iff_add_eq_zero, h2]
  have hg3 : ∀ v, g (g (g v)) = v := fun v => by
    have h := LinearEquiv.congr_fun hg v
    simpa [pow_succ, mul_apply_eq_comp] using h
  have hfix2 : ∀ a, g (g a) = a → g a = a := fun a ha => by
    have := hg3 a
    rw [ha] at this
    exact this
  have hstep : ∀ a, g (g a - a) = g a - a → g a = a := fun a ha => by
    apply hfix2
    rw [map_sub] at ha
    have : g (g a) = g a + (g a - a) := by rw [← ha]; abel
    rw [this, ← add_sub_assoc, h2, zero_sub, hneg]
  refine LinearEquiv.ext fun v => ?_
  have ha := h₃ v
  have hb := h₂ _ ha
  have hc := h₁ _ hb
  exact hstep v (hstep _ hc)

theorem imat_apply_symm_apply {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (e : V ≃ₗ[F] V) (x : V) : e (e⁻¹ x) = x := LinearEquiv.apply_symm_apply e x

theorem imat_symm_apply_apply {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (e : V ≃ₗ[F] V) (x : V) : e⁻¹ (e x) = x := LinearEquiv.symm_apply_apply e x

theorem linearEquiv_one_apply' {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (v : V) :
    (1 : V ≃ₗ[F] V) v = v := rfl

lemma lr2oom_pow_apply_of_apply_eq
    {K V : Type} [Field K] [AddCommMonoid V] [Module K V]
    (e : V ≃ₗ[K] V) (r : Equiv.Perm V) (he : ∀ v, e v = r v) (k : ℕ) (v : V) :
    ((e ^ k : V ≃ₗ[K] V) : V → V) v = (r ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, pow_succ]
      change (e ^ k) (e v) = (r ^ k) (r v)
      rw [ih (e v), he v]

theorem manyRank_one_apply {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) :
    (1 : V ≃ₗ[K] V) v = v :=
  rfl

lemma map_span_singleton_iff_Q16 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) {v : V} (hv : v ≠ 0) :
    (Submodule.span K {v}).map e.toLinearMap = Submodule.span K {v} ↔
      ∃ c : K, e v = c • v := by
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span K {e v} = Submodule.span K {v} ↔ ∃ c : K, e v = c • v
  have hev : e v ≠ 0 := fun h => hv (e.injective (by rw [h, map_zero]))
  constructor
  · intro h
    have hmem : e v ∈ Submodule.span K {v} := by
      rw [← h]
      exact Submodule.mem_span_singleton_self (e v)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun hcz => hev (by rw [hc, hcz, zero_smul])
    rw [hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) v

theorem omf_pow_apply_of_eigen {K : Type} [Field K] {V : Type} [AddCommGroup V]
    [Module K V] {T : V ≃ₗ[K] V} {u : V} {ν : K} (h : T u = ν • u) (n : ℕ) :
    (T ^ n) u = ν ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

section

open Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aut_one_apply (v : V) : (1 : V ≃ₗ[K] V) v = v := rfl

end

section

open Module Multiplicative Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] [CharP K 2] [FiniteDimensional K V] in
theorem exists_end_of_mapsTo {M : Type*} [AddCommGroup M] [Module K M]
    {φ : M →ₗ[K] V} (hφ : Function.Injective φ) {y : V ≃ₗ[K] V}
    (hy : ∀ v : M, y (φ v) ∈ LinearMap.range φ) :
    ∃ h : M →ₗ[K] M, ∀ v, φ (h v) = y (φ v) := by
  refine ⟨((LinearEquiv.ofInjective φ hφ).symm : LinearMap.range φ →ₗ[K] M) ∘ₗ
    LinearMap.codRestrict (LinearMap.range φ) (y.toLinearMap ∘ₗ φ) hy, ?_⟩
  intro v
  simp

end

section

open Polynomial
variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] [CharP F 2] [FiniteDimensional F V] in
theorem noncommProd_apply_of_eq_of_ne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → V ≃ₗ[F] V)
    (hcomm : (s : Set ι).Pairwise fun x y => Commute (g x) (g y)) {c : ι} (hc : c ∈ s)
    {x : V} (h : ∀ i ∈ s, i ≠ c → g i x = x) :
    (s.noncommProd g hcomm) x = g c x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hc (Finset.notMem_empty c)
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a g hcomm ha]
    have hcomm' : (s : Set ι).Pairwise fun x y => Commute (g x) (g y) :=
      hcomm.mono fun _ hy => Finset.mem_insert_of_mem hy
    by_cases hac : a = c
    · subst hac
      have h1 : (s.noncommProd g hcomm') x = x := by
        refine Finset.noncommProd_induction s g hcomm' (fun y => y x = x) ?_
          rfl ?_
        · intro u v hu hv
          rw [mul_apply_eq_comp, hv, hu]
        · intro i hi
          exact h i (Finset.mem_insert_of_mem hi) fun hia => ha (hia ▸ hi)
      rw [mul_apply_eq_comp, h1]
    · have hcs : c ∈ s := by
        rcases Finset.mem_insert.mp hc with hca | hcs
        · exact absurd hca.symm hac
        · exact hcs
      have h1 : (s.noncommProd g hcomm') x = g c x :=
        ih hcomm' hcs fun i hi hic => h i (Finset.mem_insert_of_mem hi) hic
      rw [mul_apply_eq_comp, h1]
      have hcomm_ac : Commute (g a) (g c) :=
        hcomm (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hcs) hac
      rw [← mul_apply_eq_comp, hcomm_ac.eq, mul_apply_eq_comp,
        h a (Finset.mem_insert_self a s) hac]

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [Finite F]

set_option linter.unusedSectionVars false in
omit [Finite F] in
theorem leaf_sign {V : Type} [AddCommGroup V] [Module F V] {g : V ≃ₗ[F] V}
    {S : Submodule F V} (hS : (∀ v ∈ S, g v = v) ∨ (∀ v ∈ S, g v = -v)) {v : V} (hv : v ∈ S)
    (hv0 : v ≠ 0) {ε : F} (hε : g v = ε • v) : ∀ u ∈ S, g u = ε • u := by
  rcases hS with h | h
  · have h1 : ε • v = v := by rw [← hε]; exact h v hv
    have h2 : ε = 1 := by
      have : (ε - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)
    intro u hu
    rw [h u hu, h2, one_smul]
  · have h1 : ε • v = -v := by rw [← hε]; exact h v hv
    have h2 : ε = -1 := by
      have : (ε + 1) • v = 0 := by rw [add_smul, h1, one_smul, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp this).resolve_right hv0)
    intro u hu
    rw [h u hu, h2, neg_one_smul]

end

section

open scoped commutatorElement
variable {K : Type} {V : Type} [Field K] [CharP K 2] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [CharP K 2] [Finite K] [FiniteDimensional K V] in
theorem oma2_t3 {z : V ≃ₗ[K] V} (hz : z ^ 3 = 1) (v : V) : z (z (z v)) = v := by
  have : (z ^ 3) v = z (z (z v)) := by simp [pow_succ]
  rw [← this, hz]
  rfl

end

section

variable {K : Type*} {E : Type*} {Γ : Type*} [Field K] [AddCommGroup E] [Module K E] [Group Γ]

theorem phi_apply_inv_apply (ρ : Γ →* (E ≃ₗ[K] E)) (g : Γ) (e : E) : ρ g (ρ g⁻¹ e) = e := by
  calc ρ g (ρ g⁻¹ e) = ρ (g * g⁻¹) e := by rw [map_mul]; rfl
    _ = e := by rw [mul_inv_cancel, map_one]; rfl

theorem phi_inv_apply_phi (ρ : Γ →* (E ≃ₗ[K] E)) (g : Γ) (e : E) : ρ g⁻¹ (ρ g e) = e := by
  calc ρ g⁻¹ (ρ g e) = ρ (g⁻¹ * g) e := by rw [map_mul]; rfl
    _ = e := by rw [inv_mul_cancel, map_one]; rfl

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
lemma funCongrLeft_single {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (j : ι) :
    LinearEquiv.funCongrLeft K K π (Pi.single j (1:K) : ι → K) =
      Pi.single (π.symm j) 1 := by
  ext i
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.single_apply,
    Pi.single_apply]
  by_cases h : π i = j
  · have h' : i = π.symm j := by rw [← h, Equiv.symm_apply_apply]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : i ≠ π.symm j := fun hh => h (by rw [hh, Equiv.apply_symm_apply])
    rw [ite_eq_right h, ite_eq_right h']

end

end

end CFSG
