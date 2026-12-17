module

public import CFSG.Holt.StarCase.Defs
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Shared.Open.FusionDefs_2

public section

namespace CFSG.Holt

open MulAction Equiv Equiv.Perm CFSG.Open
open scoped Pointwise

section SylowHelpers

variable {G : Type*} [Group G]

instance evenSubgroup_normal {Ω : Type*} [MulAction G Ω] [Fintype Ω] [DecidableEq Ω] :
    (evenSubgroup G Ω).Normal := by
  unfold evenSubgroup
  infer_instance

variable [Finite G] {p : ℕ} [Fact p.Prime]

theorem fusionIsSylowIn_inf_of_le_normalizer {P K N : Subgroup G} (hP : fusionIsSylowIn p P K)
    (hNK : N ≤ K) (hKN : K ≤ Subgroup.normalizer (N : Set G)) : fusionIsSylowIn p (P ⊓ N) N :=
  fusionIsSylowIn_of_isSylowOf (CFSG.ABGLocalTools.IsSylowOf.inf_of_le_normalizer
    (exists_sylow_map_eq_of_fusionIsSylowIn hP) hNK hKN)

omit [Finite G] [Fact p.Prime] in
theorem mem_of_fusionIsSylowIn_of_commute {P K : Subgroup G} {t : G} (hP : fusionIsSylowIn p P K)
    (htK : t ∈ K) (ht : IsPGroup p (Subgroup.zpowers t)) (hc : ∀ x ∈ P, x * t = t * x) :
    t ∈ P := by
  have hconj : ∀ x ∈ P, t * x * t⁻¹ = x := fun x hx => by rw [← hc x hx, mul_inv_cancel_right]
  have hN : Subgroup.zpowers t ≤ Subgroup.normalizer (P : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx => (hconj x hx).symm ▸ hx, fun hx => ?_⟩
    have h := hconj _ hx
    rw [mul_left_inj, mul_right_inj] at h
    exact h ▸ hx
  have hsup := hP.2.2 _ (sup_le hP.1 (Subgroup.zpowers_le.mpr htK))
    (hP.2.1.to_sup_of_normal_left' ht hN) le_sup_left
  exact hsup ▸ (le_sup_right : Subgroup.zpowers t ≤ P ⊔ _) (Subgroup.mem_zpowers t)

end SylowHelpers

end CFSG.Holt
