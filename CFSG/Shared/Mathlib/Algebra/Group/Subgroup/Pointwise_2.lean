module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace CFSG.Quasithin.H13.AS91
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_conj_smul {g x : G} {Y : Subgroup G} : x ∈ MulAut.conj g • Y ↔ g⁻¹ * x * g ∈ Y := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]

end CFSG.Quasithin.H13.AS91

namespace CFSG.FeitThompson
open Pointwise
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {X : Type*} [Group X] {P : Subgroup X}

public theorem conj_smul_eq_map_conj (x : X) (P : Subgroup X) :
    MulAut.conj x • P = P.map (MulAut.conj x) := by
  rw [pointwise_smul_def]; rfl

end CFSG.FeitThompson

namespace CFSG.FeitThompson
open Pointwise
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem conj_smul_eq_iff_mem_normalizer {g : G} {S : Subgroup G} :
    MulAut.conj g • S = S ↔ g ∈ normalizer (S : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.pointwise_smul_def]; rfl

end CFSG.FeitThompson

namespace CFSG.EvenSmallLie.OmegaEight.Stage0
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_sup_zpowers_iff {K : Subgroup G} {g : G} (hg : g ∈ normalizer (K : Set G)) {x : G} :
    x ∈ K ⊔ zpowers g ↔ ∃ k ∈ K, ∃ n : ℤ, x = k * g ^ n := by
  have h := coe_mul_of_right_le_normalizer_left K (zpowers g) (zpowers_le.2 hg)
  rw [← SetLike.mem_coe, h, Set.mem_mul]
  constructor
  · rintro ⟨k, hk, z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hz
    exact ⟨k, hk, n, rfl⟩
  · rintro ⟨k, hk, n, rfl⟩
    exact ⟨k, hk, g ^ n, zpow_mem (mem_zpowers g) n, rfl⟩

end CFSG.EvenSmallLie.OmegaEight.Stage0
