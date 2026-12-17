module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Tactic.Group
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Divisibility.Finite`

Lemmas about notions from `Mathlib.Algebra.Divisibility.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cyc_sq_unique {H : Type} [Group H] [Finite H] [IsCyclic H] {a b : H} (ha : a ≠ 1)
    (hb : b ≠ 1) (ha2 : a ^ 2 = 1) (hb2 : b ^ 2 = 1) : a = b := by
  by_contra hab
  classical
  have := Fintype.ofFinite H
  have h := IsCyclic.card_pow_eq_one_le (α := H) (n := 2) two_pos
  have hsub : ({1, a, b} : Finset H) ⊆ Finset.filter (fun x : H => x ^ 2 = 1) Finset.univ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have h3 : ({1, a, b} : Finset H).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]), Finset.card_pair hab]
  have := Finset.card_le_card hsub
  omega

theorem eq_of_mul_self_eq_one_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {a b : G} (ha : a * a = 1) (hb : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  classical
  have := Fintype.ofFinite G
  by_contra hab
  have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) two_pos
  have hsub : ({1, a, b} : Finset G) ⊆ Finset.univ.filter fun g => g ^ 2 = 1 := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [sq, ha, hb]
  have hcard : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha1, Ne.symm hb1]), Finset.card_pair hab]
  have := Finset.card_le_card hsub
  omega

theorem eq_of_sq_eq_one_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C] {x y : C}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  have : Fintype C := Fintype.ofFinite C
  classical
  by_contra hxy
  have hsub : ({1, x, y} : Finset C) ⊆ Finset.univ.filter (fun a : C => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simp
    · simpa using hx
    · simpa using hy
  have hcard := (Finset.card_le_card hsub).trans (IsCyclic.card_pow_eq_one_le (by norm_num))
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx1, Ne.symm hy1]),
    Finset.card_pair hxy] at hcard
  omega

theorem eq_or_eq_of_pow_three {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {τ τ' : G} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) (hτ' : τ' ^ 3 = 1) :
    τ' = 1 ∨ τ' = τ ∨ τ' = τ ^ 2 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 3) (by norm_num)
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    apply hτ1
    calc τ = τ ^ 3 * (τ ^ 2)⁻¹ := by group
      _ = 1 := by rw [hτ, h]; group
  have hττ2 : τ ≠ τ ^ 2 := by
    intro h
    apply hτ1
    calc τ = τ ^ 2 * τ⁻¹ := by group
      _ = 1 := by rw [← h]; group
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hsub : ({1, τ, τ ^ 2, τ'} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 3 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with rfl | rfl | rfl | rfl
    · exact one_pow 3
    · exact hτ
    · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hτ, one_pow]
    · exact hτ'
  have hcard : ({1, τ, τ ^ 2, τ'} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h3)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hττ2, Ne.symm h2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hτ1, Ne.symm hτ2, Ne.symm h1⟩
  have := Finset.card_le_card hsub
  omega

theorem inv_mem_of_mul_closed {H : Type*} [Group H] [Finite H] {S : Set H} (h1 : (1 : H) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {x : H} (hx : x ∈ S) : x⁻¹ ∈ S := by
  have hpow : ∀ k : ℕ, x ^ k ∈ S := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hn := orderOf_pos x
  have e : x⁻¹ = x ^ (orderOf x - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]
  rw [e]
  exact hpow _

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
set_option autoImplicit false in
theorem conj_t_zpow_of {x₂ x₃ r : G} (ht₃ : r * x₃ * r⁻¹ = x₃ * x₂) (hc : Commute x₂ x₃)
    (n : ℤ) : x₃ ^ n * r * (x₃ ^ n)⁻¹ = x₂ ^ (-n) * r := by
  have h1 : r * x₃ ^ (-n) * r⁻¹ = x₃ ^ (-n) * x₂ ^ (-n) := by
    rw [← conj_zpow, ht₃, hc.symm.mul_zpow]
  calc x₃ ^ n * r * (x₃ ^ n)⁻¹
      = x₃ ^ n * (r * x₃ ^ (-n) * r⁻¹) * r := by group
    _ = x₂ ^ (-n) * r := by rw [h1]; group

end

section

variable {G : Type} [Group G]

theorem conj_inv_mem_of_maps [Finite G] {S : Set G} {g : G} (h : ∀ x ∈ S, g * x * g⁻¹ ∈ S) :
    ∀ x ∈ S, g⁻¹ * x * g ∈ S := by
  classical
  let φ : ↥S → ↥S := fun v => ⟨g * v * g⁻¹, h v v.2⟩
  have hinj : Function.Injective φ := by
    intro v v' hvv
    have : g * (v : G) * g⁻¹ = g * (v' : G) * g⁻¹ := congrArg Subtype.val hvv
    exact Subtype.ext (by simpa using this)
  intro x hx
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinj ⟨x, hx⟩
  have h1 : g * (v : G) * g⁻¹ = x := congrArg Subtype.val hv
  have h2 : g⁻¹ * x * g = v := by rw [← h1]; group
  rw [h2]
  exact v.2

end

section

theorem sfm4_cube_roots_cyclic {G : Type} [Group G] [Finite G] [IsCyclic G] {σ x : G}
    (hσ3 : σ ^ 3 = 1) (hσ1 : σ ≠ 1) (hx : x ^ 3 = 1) : x = 1 ∨ x = σ ∨ x = σ ^ 2 := by
  classical
  have := Fintype.ofFinite G
  have hσ2 : σ ^ 2 ≠ 1 := by
    intro h
    apply hσ1
    have h4 : σ ^ 4 = σ := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hσ3, one_mul]
    have h4' : σ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, one_pow]
    exact h4.symm.trans h4'
  have hss : σ ≠ σ ^ 2 := by
    intro h
    apply hσ1
    have h' : σ * σ = σ * 1 := by rw [mul_one, ← pow_two]; exact h.symm
    exact mul_left_cancel h'
  have hne : (1 : G) ≠ σ := fun h => hσ1 h.symm
  have hne' : (1 : G) ≠ σ ^ 2 := fun h => hσ2 h.symm
  have hcard : ({1, σ, σ ^ 2} : Finset G).card = 3 :=
    Finset.card_eq_three.2 ⟨1, σ, σ ^ 2, hne, hne', hss, rfl⟩
  have hle : (Finset.univ.filter fun a : G => a ^ 3 = 1).card ≤ 3 :=
    IsCyclic.card_pow_eq_one_le (by norm_num)
  have hsub : ({1, σ, σ ^ 2} : Finset G) ⊆ Finset.univ.filter fun a : G => a ^ 3 = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ha with rfl | rfl | rfl
    · exact one_pow 3
    · exact hσ3
    · rw [← pow_mul, mul_comm, pow_mul, hσ3, one_pow]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hxS : x ∈ Finset.univ.filter fun a : G => a ^ 3 = 1 := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx⟩
  rw [← heq] at hxS
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxS

theorem unique_square_one {K : Type*} [Group K] [Finite K]
    [IsCyclic K] (u v : K) (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1) :
    u = v := by
  classical
  have heq : Subgroup.zpowers u = Subgroup.zpowers v := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hu2 hu1, orderOf_eq_prime hv2 hv1]
  have hmem : u ∈ Subgroup.zpowers v := heq ▸ Subgroup.mem_zpowers u
  have hrange := (mem_zpowers_iff_mem_range_orderOf (x := v) (y := u)).mp hmem
  rw [orderOf_eq_prime hv2 hv1, Finset.mem_image] at hrange
  obtain ⟨j, hjrange, hj⟩ := hrange
  rw [Finset.mem_range] at hjrange
  interval_cases j
  · rw [pow_zero] at hj
    exact absurd hj.symm hu1
  · rw [pow_one] at hj
    exact hj.symm

section

variable {V : Type} [CommGroup V] [Finite V]

omit [CommGroup V] [Finite V] in
theorem not_isCyclic_of_four_cubes {C : Type*} [Group C] [Finite C] {α β : C}
    (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1) (h1 : α ≠ 1) (h2 : β ≠ 1) (h3 : β ≠ α) (h4 : β ≠ α⁻¹) :
    ¬ IsCyclic C := by
  classical
  intro hcyc
  have : Fintype C := Fintype.ofFinite C
  have hle := IsCyclic.card_pow_eq_one_le (α := C) (n := 3) (by norm_num)
  have hα3 : α⁻¹ ^ 3 = 1 := by rw [inv_pow, hα, inv_one]
  have hαinv : α⁻¹ ≠ α := by
    intro h
    apply h1
    have h5 : α * α = 1 := by
      nth_rewrite 1 [← h]
      exact inv_mul_cancel α
    have h6 : α ^ 3 = α := by rw [pow_succ, pow_two, h5, one_mul]
    rw [← h6]
    exact hα
  have e1 : (1 : C) ≠ α := h1.symm
  have e2 : (1 : C) ≠ α⁻¹ := fun h => h1 (inv_eq_one.mp h.symm)
  have e3 : (1 : C) ≠ β := h2.symm
  have e4 : α ≠ α⁻¹ := hαinv.symm
  have e5 : α ≠ β := h3.symm
  have e6 : α⁻¹ ≠ β := h4.symm
  have hsub : ({1, α, α⁻¹, β} : Finset C) ⊆ Finset.univ.filter (fun a : C => a ^ 3 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with h | h | h | h <;> rw [h]
    · exact one_pow 3
    · exact hα
    · exact hα3
    · exact hβ
  have hcard : ({1, α, α⁻¹, β} : Finset C).card = 4 := by
    simp [Finset.card_insert_of_notMem, e1, e2, e3, e4, e5, e6]
  have := Finset.card_le_card hsub
  omega

end

end

end CFSG
