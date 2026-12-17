module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.PGroup
public import Init.Core
public import Init.Data.Zero
public import Mathlib.Topology.Closure

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Cyclic`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Cyclic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem barC_proper {G : Type} [Group G] (hs : IsSimpleGroup G)
    (hn : ∃ a b : G, a * b ≠ b * a) {x : G} (hx : orderOf x = 2) :
    centralizer ({x} : Set G) ≠ ⊤ := by
  intro h
  have hxc : x ∈ center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ centralizer ({x} : Set G) := h ▸ Subgroup.mem_top g
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this x rfl).symm
  rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | ht
  · rw [hb, Subgroup.mem_bot] at hxc
    rw [hxc, orderOf_one] at hx
    omega
  · obtain ⟨a, b, hab⟩ := hn
    exact hab ((Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b)) a)

theorem closure_orderOf_eq_two_eq_top {M : Type*} [Group M] [IsSimpleGroup M] {x : M}
    (hx : orderOf x = 2) : Subgroup.closure {y : M | orderOf y = 2} = ⊤ := by
  have hconj : Group.conjugatesOfSet {y : M | orderOf y = 2} ⊆ {y : M | orderOf y = 2} := by
    intro z hz
    obtain ⟨a, ha, c, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    exact (SemiconjBy.orderOf_eq _ hc).symm.trans ha
  have hle : Subgroup.normalClosure {y : M | orderOf y = 2} ≤
      Subgroup.closure {y : M | orderOf y = 2} := Subgroup.closure_mono hconj
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (Subgroup.normalClosure {y : M | orderOf y = 2}) with h | h
  · have hx1 : x ∈ (⊥ : Subgroup M) := h ▸ Subgroup.subset_normalClosure hx
    rw [Subgroup.mem_bot] at hx1
    rw [hx1, orderOf_one] at hx
    exact absurd hx (by norm_num)
  · exact eq_top_iff.mpr (h ▸ hle)

theorem exists_odd_orderOf {L : Type*} [Group L] [Finite L]
    [IsSimpleGroup L] (hnonab : ∃ a b : L, a * b ≠ b * a) :
    ∃ g : L, g ≠ 1 ∧ Odd (orderOf g) := by
  by_contra hcon
  have hall : ∀ g : L, g ≠ 1 → ¬ Odd (orderOf g) := fun g hg hodd => hcon ⟨g, hg, hodd⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 L := by
    rw [IsPGroup.iff_orderOf]
    intro g
    obtain ⟨k, m, hm, hgm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
    refine ⟨k, ?_⟩
    have hdvd : m ∣ orderOf g := ⟨2 ^ k, by rw [hgm, mul_comm]⟩
    have hord := orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd
    have hdiv : orderOf g / m = 2 ^ k := by
      rw [hgm, Nat.mul_div_cancel _ hm.pos]
    rw [hdiv] at hord
    by_cases h1 : g ^ 2 ^ k = 1
    · rw [h1, orderOf_one] at hord
      rw [hgm, ← hord, mul_one]
    · exact absurd (hord ▸ hm) (hall _ h1)
  have hcen : Nontrivial (Subgroup.center L) := h2.center_nontrivial
  have htop : Subgroup.center L = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center L) with h | h
    · exfalso
      rw [h] at hcen
      exact (Subgroup.nontrivial_iff_ne_bot ⊥).mp hcen rfl
    · exact h
  obtain ⟨a, b, hab⟩ := hnonab
  have ha : a ∈ Subgroup.center L := htop ▸ Subgroup.mem_top a
  exact hab (Subgroup.mem_center_iff.mp ha b).symm

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem not_forall_commute_of_card_eight (hs : IsSimpleGroup G) {E : Subgroup G}
    (hE8 : Nat.card E = 8) {t : G} (ht : orderOf t = 2) : ¬ ∀ g : G, g * t = t * g := by
  intro hcen
  have := hs
  have ht1 : t ≠ 1 := fun h1 => by rw [h1, orderOf_one] at ht; omega
  have hn : (zpowers t).Normal :=
    normal_of_le_center (zpowers_le.mpr (mem_center_iff.mpr hcen))
  rcases hn.eq_bot_or_eq_top with h | h
  · have h1 := mem_zpowers t
    rw [h, mem_bot] at h1
    exact ht1 h1
  · have h1 : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ht]
    rw [h, card_top] at h1
    have h2 := E.card_le_card_group
    omega

end

section

open scoped commutatorElement in
open Subgroup in
theorem centralizer_ne_top_of_simple {Y : Type} [Group Y] [IsSimpleGroup Y]
    (hnonab : ∃ a b : Y, a * b ≠ b * a) {s : Y} (hs : orderOf s = 2) :
    centralizer ({s} : Set Y) ≠ ⊤ := by
  intro htop
  have hc : s ∈ center Y := by
    have := Subgroup.centralizer_eq_top_iff_subset.1 htop
    simpa using this
  have hZ : center Y = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Y) with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨a, b, hab⟩ := hnonab
      exact hab (Subgroup.mem_center_iff.mp (by rw [h1]; exact Subgroup.mem_top b) a)
  rw [hZ, Subgroup.mem_bot] at hc
  rw [hc, orderOf_one] at hs
  exact absurd hs (by norm_num)

open Subgroup in
theorem closure_odd_eq_top_of_isSimpleGroup {M : Type*} [Group M] [IsSimpleGroup M] {y₀ : M}
    (hy₀ : y₀ ≠ 1) (hodd : Odd (orderOf y₀)) :
    closure {y : M | Odd (orderOf y)} = ⊤ := by
  have hconj : Group.conjugatesOfSet {y : M | Odd (orderOf y)} ⊆ {y : M | Odd (orderOf y)} := by
    intro x hx
    obtain ⟨a, ha, c, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rwa [← hc.orderOf_eq]
  have hN : normalClosure {y : M | Odd (orderOf y)} = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (normalClosure {y : M | Odd (orderOf y)})
      with h | h
    · exfalso
      have h0 := subset_normalClosure (show y₀ ∈ {y : M | Odd (orderOf y)} from hodd)
      rw [h] at h0
      exact hy₀ ((Subgroup.mem_bot).1 h0)
    · exact h
  rw [eq_top_iff, ← hN]
  exact closure_mono hconj

end

end CFSG
