module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Exponent

public section

namespace CFSG.ShultStronglyClosedTI.LinearChain.RootQuotientClasses

variable {G : Type*} [Group G]

theorem dvd_two_pow_factorization {q n e : ℕ} (hq : q = 2 ^ e) (hn : n ≠ 0) (h : q ∣ n) :
    q ∣ 2 ^ n.factorization 2 := by
  subst hq
  exact Nat.pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h)

theorem mem_image_mul_left_iff {Q : Subgroup G} {u x : G} :
    x ∈ (fun y => u * y) '' (Q : Set G) ↔ u⁻¹ * x ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [inv_mul_cancel_left]
  · intro hx
    exact ⟨u⁻¹ * x, hx, mul_inv_cancel_left u x⟩

theorem mem_normalizer_image_mul_left_iff {Q : Subgroup G} {u g : G}
    (hg : g ∈ Subgroup.normalizer (Q : Set G)) :
    g ∈ Subgroup.normalizer ((fun y => u * y) '' (Q : Set G)) ↔ u⁻¹ * (g⁻¹ * u * g) ∈ Q := by
  constructor
  · intro hgN
    exact mem_image_mul_left_iff.mp
      ((Subgroup.mem_set_normalizer_iff''.mp hgN u).mp ⟨1, Q.one_mem, mul_one u⟩)
  · intro hy
    rw [Subgroup.mem_set_normalizer_iff'']
    intro n
    rw [mem_image_mul_left_iff, mem_image_mul_left_iff]
    have hfac : u⁻¹ * (g⁻¹ * n * g) = u⁻¹ * (g⁻¹ * u * g) * (g⁻¹ * (u⁻¹ * n) * g) := by group
    rw [hfac, Q.mul_mem_cancel_left hy]
    exact Subgroup.mem_normalizer_iff''.mp hg _

theorem le_normalizer_of_inv_conj_mem {H Q : Subgroup G}
    (hQn : ∀ k ∈ H, ∀ v ∈ Q, k⁻¹ * v * k ∈ Q) : H ≤ Subgroup.normalizer (Q : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff'']
  intro x
  refine ⟨hQn g hg x, fun hx => ?_⟩
  have h' := hQn g⁻¹ (H.inv_mem hg) _ hx
  rwa [inv_inv, show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at h'

theorem conj_mem_inf_centralizer {H Q : Subgroup G}
    (hQn : ∀ k ∈ H, ∀ v ∈ Q, k⁻¹ * v * k ∈ Q) {g x : G} (hg : g ∈ H)
    (hx : x ∈ H ⊓ Subgroup.centralizer (Q : Set G)) :
    g * x * g⁻¹ ∈ H ⊓ Subgroup.centralizer (Q : Set G) := by
  refine Subgroup.mem_inf.mpr ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro v hv
  have hc := Subgroup.mem_centralizer_iff.mp hx.2 _ (hQn g hg v hv)
  calc v * (g * x * g⁻¹) = g * ((g⁻¹ * v * g) * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * v * g)) * g⁻¹ := by rw [hc]
    _ = g * x * g⁻¹ * v := by group

theorem orderOf_map_eq_two {C Q : Subgroup G} {E : Type*} [Group E] (π : ↥C →* E)
    (hπ : ∀ x y, π x = π y ↔ (x : G)⁻¹ * y ∈ Q) {x : ↥C}
    (hx2 : (x : G) ^ 2 = 1) (hxQ : (x : G) ∉ Q) : orderOf (π x) = 2 := by
  apply orderOf_eq_prime
  · rw [← map_pow, show x ^ 2 = 1 from Subtype.ext (by simpa using hx2), map_one]
  · intro h1
    rw [← map_one π, hπ] at h1
    apply hxQ
    simpa using h1

end CFSG.ShultStronglyClosedTI.LinearChain.RootQuotientClasses
