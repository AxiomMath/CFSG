module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

namespace CFSG.LieType.Chevalley.E6EvenRootTorus
open Subgroup
variable {C : Type*} [Group C] [Finite C]

public theorem map_mem_normalizer (β : MulAut C) {S : Subgroup C} (hS : ∀ x ∈ S, β x ∈ S) {y : C}
    (hy : y ∈ normalizer (S : Set C)) : β y ∈ normalizer (S : Set C) := by
  rw [← map_eq_of_le β hS, ← Subgroup.map_equiv_normalizer_eq]
  exact Subgroup.mem_map_of_mem _ hy

end CFSG.LieType.Chevalley.E6EvenRootTorus

namespace CFSG.Sporadic.Th
variable {G : Type*} {Y : Type*} [Group G] [MulAction G Y]

public theorem smul_mem_of_closure {a b : G} (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    {S : Set Y} (hS : S.Finite) (ha : ∀ y ∈ S, a • y ∈ S) (hb : ∀ y ∈ S, b • y ∈ S)
    (g : G) : ∀ y ∈ S, g • y ∈ S := by
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  | one => intro y hy; simpa using hy
  | mul x z _ _ hx hz =>
    intro y hy
    rw [mul_smul]
    exact hx _ (hz y hy)
  | inv x _ hx => exact inv_smul_mem_of_finite hS hx

end CFSG.Sporadic.Th

namespace CFSG.EvenSmallLie.UnitarySix.YamadaD
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_normalizer_commutator [Finite G] {A B : Subgroup G} {y : G}
    (hA : y ∈ normalizer (A : Set G)) (hB : y ∈ normalizer (B : Set G)) :
    y ∈ normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := by
  apply mem_normalizer_of_forall
  have hle : ⁅A, B⁆ ≤ ⁅A, B⁆.comap (MulAut.conj y).toMonoidHom := by
    rw [commutator_le]
    intro a ha b hb
    change y * ⁅a, b⁆ * y⁻¹ ∈ ⁅A, B⁆
    rw [conjugate_commutatorElement]
    exact commutator_mem_commutator ((mem_normalizer_iff.mp hA a).mp ha)
      ((mem_normalizer_iff.mp hB b).mp hb)
  exact fun c hc => hle hc

end CFSG.EvenSmallLie.UnitarySix.YamadaD
