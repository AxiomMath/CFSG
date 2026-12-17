module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.GCD
public import Init.Core
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.FreeGroup.Basic`

Lemmas about notions from `Mathlib.GroupTheory.FreeGroup.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem conj_inv_mem {G : Type*} [Group G] {S : Subgroup G} {τ : G} {k : ℕ}
    (hτ : τ ^ 2 ^ k = 1) (hS : ∀ x ∈ S, τ * x * τ⁻¹ ∈ S) : ∀ x ∈ S, τ⁻¹ * x * τ ∈ S := by
  have hj : ∀ j : ℕ, ∀ x ∈ S, τ ^ j * x * (τ ^ j)⁻¹ ∈ S := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have h1 := hS _ (ih x hx)
      rw [pow_succ', _root_.mul_inv_rev]
      simpa only [mul_assoc] using h1
  have h1 : τ ^ (2 ^ k - 1) = τ⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hτ])
  intro x hx
  simpa only [h1, inv_inv] using hj (2 ^ k - 1) x hx

theorem hom_freeLift {α H K : Type*} [Group H] [Group K] (φ : H →* K) (f : α → H)
    (x : FreeGroup α) : φ (FreeGroup.lift f x) = FreeGroup.lift (φ ∘ f) x :=
  FreeGroup.lift_unique (φ.comp (FreeGroup.lift f)) fun a => by simp

theorem lift_mk_cons {α H : Type*} [Group H] (f : α → H) (a : α × Bool) (w : List (α × Bool)) :
    FreeGroup.lift f (FreeGroup.mk (a :: w)) =
      cond a.2 (f a.1) (f a.1)⁻¹ * FreeGroup.lift f (FreeGroup.mk w) := by
  simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons]

theorem lift_mk_single {m : ℕ} {E : Type*} [Group E] (f : Fin m → E) (i : Fin m) :
    FreeGroup.lift f (FreeGroup.mk [(i, true)]) = f i :=
  FreeGroup.lift_apply_of

theorem mem_of_pow_three_mem {G : Type*} [Group G] {H : Subgroup G} {x : G} (h3 : x ^ 3 ∈ H)
    (h2 : ∃ k : ℕ, x ^ 2 ^ k = 1) : x ∈ H := by
  obtain ⟨k, hk⟩ := h2
  have hc : Nat.Coprime 3 (orderOf x) :=
    (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2)).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one hk)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hc
  rw [← hm]
  exact pow_mem h3 m

theorem mem_of_sq_mem_of_pow_three {Y : Type*} [Group Y] {N : Subgroup Y} {g : Y} {a : ℕ}
    (hg : g ^ 3 ^ a = 1) (hg2 : g ^ 2 ∈ N) : g ∈ N := by
  obtain ⟨t, ht⟩ : Odd (3 ^ a) := Odd.pow (by decide)
  have e : g ^ (2 * (t + 1)) = g := by
    rw [show 2 * (t + 1) = 3 ^ a + 1 by omega, pow_succ, hg, one_mul]
  rw [← e, pow_mul]
  exact N.pow_mem hg2 _

section

open Subgroup
variable {G : Type*} [Group G] (img : Fin 7 → G)

theorem lift_append (u v : List (Fin 7 × Bool)) :
    FreeGroup.lift img (FreeGroup.mk (u ++ v)) =
      FreeGroup.lift img (FreeGroup.mk u) * FreeGroup.lift img (FreeGroup.mk v) := by
  rw [← FreeGroup.mul_mk, map_mul]

end

section

variable {G : Type*} [Group G]

theorem lift_mk_prod (g : Fin 7 → G) (r : List (Fin 7 × Bool)) :
    FreeGroup.lift g (FreeGroup.mk r) = (r.map fun x => if x.2 then g x.1 else (g x.1)⁻¹).prod := by
  induction r with
  | nil => simp
  | cons x r ih =>
    have e1 : x :: r = [x] ++ r := rfl
    rw [e1, ← FreeGroup.mul_mk, map_mul, ih]
    obtain ⟨i, s⟩ := x
    cases s
    · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      simp [this]
    · have : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      simp [this]

end

section

variable {X : Type*} [Group X]

theorem lift_mk_nil (ρ : Fin 6 → X) : FreeGroup.lift ρ (FreeGroup.mk []) = 1 := by
  rw [← FreeGroup.one_eq_mk, map_one]

end

section

open scoped IsMulCommutative commutatorElement in
theorem lemma2_powerClosure_eq_range
    {P : Type*} [Group P] {A : Subgroup P}
    (hA_abelian : IsMulCommutative A) (n : ℕ) :
    Subgroup.closure {x : P | ∃ a : A, (a : P) ^ n = x} =
      (powMonoidHom n : A →* A).range.map A.subtype := by
  let : IsMulCommutative A := hA_abelian
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x ⟨a, rfl⟩
    exact Subgroup.mem_map.mpr
      ⟨a ^ n, MonoidHom.mem_range.mpr ⟨a, rfl⟩, rfl⟩
  · rintro x hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases MonoidHom.mem_range.mp hy with ⟨a, rfl⟩
    exact Subgroup.subset_closure ⟨a, rfl⟩

section

open Subgroup
variable {H : Type*} [Group H]

theorem lift_mk_congr_fin7 {f f' : Fin 7 → H} {w : List (Fin 7 × Bool)}
    (h : ∀ p ∈ w, f p.1 = f' p.1) :
    FreeGroup.lift f (FreeGroup.mk w) = FreeGroup.lift f' (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk]
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

end

section

open Subgroup
variable {Y : Type} [Group Y]

theorem glue_mem_of_pow_mem {A : Subgroup Y} {t : Y} {m j : ℕ} (hcop : Nat.Coprime m (2 ^ j))
    (ht : t ^ (2 ^ j) = 1) (hm : t ^ m ∈ A) : t ∈ A := by
  have hc : Nat.Coprime m (orderOf t) :=
    Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one ht) hcop
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime hc
  rw [← ha]
  exact pow_mem hm a

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem closure_twoElements_subgroup_eq_top {R : Subgroup G}
    (hgen : ∃ S : Set G, (∀ x ∈ S, ∃ n : ℕ, x ^ (2 ^ n) = 1) ∧ R = Subgroup.closure S) :
    (⊤ : Subgroup ↥R) ≤ Subgroup.closure {x : ↥R | ∃ n : ℕ, x ^ 2 ^ n = 1} := by
  obtain ⟨S, hS2, hSR⟩ := hgen
  have hSsub : ∀ x ∈ S, x ∈ R := fun x hx => by
    rw [hSR]
    exact Subgroup.subset_closure hx
  let S' : Set ↥R := {x | (x : G) ∈ S}
  have hS'2 : ∀ x ∈ S', ∃ n : ℕ, x ^ 2 ^ n = 1 := by
    rintro x hx
    obtain ⟨n, hn⟩ := hS2 (x : G) hx
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have hS'gen : Subgroup.closure S' = ⊤ := by
    have himg : R.subtype '' S' = S := by
      ext x
      exact ⟨fun h => by obtain ⟨y, hy, rfl⟩ := h; exact hy,
        fun hx => ⟨⟨x, hSsub x hx⟩, hx, rfl⟩⟩
    have hmap : (Subgroup.closure S').map R.subtype = R := by
      rw [MonoidHom.map_closure, himg]
      exact hSR.symm
    refine Subgroup.map_injective R.subtype_injective ?_
    rw [hmap, Subgroup.map_top, Subgroup.range_subtype]
  rw [← hS'gen]
  exact Subgroup.closure_mono hS'2

end

end

end CFSG
