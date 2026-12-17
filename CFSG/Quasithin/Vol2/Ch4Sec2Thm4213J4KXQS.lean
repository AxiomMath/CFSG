module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Foundations.Basic
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Foundations.Basic

public section

namespace CFSG.Quasithin.H13.Ch4.J4KX

open Subgroup
open scoped commutatorElement

section Generic

variable {Q : Type} [Group Q]

theorem hom_trivial_of_commuting_values {A : Type} [Group A] (hP : ⁅(⊤ : Subgroup Q), ⊤⁆ = (⊤ : Subgroup Q))
    (f : Q →* A) (S : Set A) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (hf : ∀ q, f q ∈ S) : ∀ q, f q = 1 := by
  have hker : (⊤ : Subgroup Q) ≤ f.ker := by
    rw [← hP]
    refine commutator_le.mpr fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv]
    have h := hS _ (hf a) _ (hf b)
    calc f a * f b * (f a)⁻¹ * (f b)⁻¹ = (f b * f a) * (f a)⁻¹ * (f b)⁻¹ := by rw [h]
      _ = 1 := by group
  intro q
  exact MonoidHom.mem_ker.mp (hker (Subgroup.mem_top q))

theorem center_quot_eq (hP : ⁅(⊤ : Subgroup Q), ⊤⁆ = (⊤ : Subgroup Q)) (N : Subgroup Q) [N.Normal]
    (hN : N ≤ Subgroup.center Q) :
    Subgroup.center (Q ⧸ N) = (Subgroup.center Q).map (QuotientGroup.mk' N) := by
  have hπ : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective _
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := hπ y
    have hval : ∀ q : Q, ⁅x, q⁆ ∈ Subgroup.center Q := by
      intro q
      apply hN
      have h1 : (QuotientGroup.mk' N) ⁅x, q⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.mp hy (QuotientGroup.mk' N q)).symm
      exact (QuotientGroup.eq_one_iff _).mp h1
    have hmul : ∀ a b : Q, ⁅x, a * b⁆ = ⁅x, a⁆ * ⁅x, b⁆ := by
      intro a b
      have hconj : a * ⁅x, b⁆ * a⁻¹ = ⁅x, b⁆ := by
        rw [Subgroup.mem_center_iff.mp (hval b) a]
        group
      rw [cmE_mul_right, hconj]
    let f : Q →* Q := MonoidHom.mk' (fun q => ⁅x, q⁆) hmul
    have htriv := hom_trivial_of_commuting_values hP f (Subgroup.center Q : Set Q)
      (fun a ha b _ => (Subgroup.mem_center_iff.mp ha b).symm) hval
    have hxc : x ∈ Subgroup.center Q := by
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      exact (commutatorElement_eq_one_iff_mul_comm.mp (htriv g)).symm
    exact Subgroup.mem_map.mpr ⟨x, hxc, rfl⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨q, rfl⟩ := hπ g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz q]

theorem isQuasisimple_quot_of_le_center (hQ : CFSG.IsQuasisimple Q) (N : Subgroup Q) [N.Normal]
    (hN : N ≤ Subgroup.center Q) : CFSG.IsQuasisimple (Q ⧸ N) := by
  have hπ : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective _
  have hcomm : commutator (Q ⧸ N) = ⊤ := by
    have h1 : Subgroup.map (QuotientGroup.mk' N) ⁅(⊤ : Subgroup Q), ⊤⁆ = (⊤ : Subgroup (Q ⧸ N)) := by
      rw [show ⁅(⊤ : Subgroup Q), ⊤⁆ = (⊤ : Subgroup Q) from hQ.1.commutator_eq_top]
      exact Subgroup.map_top_of_surjective _ hπ
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hπ] at h1
    exact h1
  have hc := center_quot_eq hQ.1.commutator_eq_top N hN
  have e1 := QuotientGroup.quotientMulEquivOfEq hc
  have e2 := QuotientGroup.quotientQuotientEquivQuotient N (Subgroup.center Q) hN
  have ε := e1.trans e2
  refine ⟨⟨hcomm⟩, ?_, ?_⟩
  · have := hQ.2.1
    exact MulEquiv.isSimpleGroup ε
  · exact nonab_of_mulEquiv ε.symm hQ.2.2

theorem isQuasisimple_of_quot_le_center (hP : Group.IsPerfect Q) (N : Subgroup Q)
    [N.Normal] (hN : N ≤ Subgroup.center Q) (hq : CFSG.IsQuasisimple (Q ⧸ N)) :
    CFSG.IsQuasisimple Q := by
  have hc := center_quot_eq hP.commutator_eq_top N hN
  have e1 := QuotientGroup.quotientMulEquivOfEq hc
  have e2 := QuotientGroup.quotientQuotientEquivQuotient N (Subgroup.center Q) hN
  have ε := e1.trans e2
  have := hq.2.1
  refine ⟨hP, ?_, ?_⟩
  · exact MulEquiv.isSimpleGroup ε.symm
  · exact nonab_of_mulEquiv ε hq.2.2

theorem subgroup_eq_of_normal_quasisimple {X : Type} [Group X] {K' K : Subgroup X}
    (hK' : CFSG.IsQuasisimple ↥K') (hK : CFSG.IsQuasisimple ↥K) (hKK' : K ≤ K')
    (hn : (K.subgroupOf K').Normal) : K = K' := by
  rcases LocalAnalysis.UniquenessCase.PartOne.Section8.k89kf_normal_dichotomy hK' (K.subgroupOf K') with hc | htop
  · exfalso
    obtain ⟨a, b, hab⟩ := hK.2.2
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    apply hab
    have hcomm : (a' : X) * b' = b' * a' := by
      have hmem : (⟨a', hKK' a'.2⟩ : ↥K') ∈ K.subgroupOf K' := Subgroup.mem_subgroupOf.mpr a'.2
      have hmem' : (⟨b', hKK' b'.2⟩ : ↥K') ∈ K.subgroupOf K' := Subgroup.mem_subgroupOf.mpr b'.2
      have := Subgroup.mem_center_iff.mp (hc hmem) ⟨b', hKK' b'.2⟩
      have h2 := congrArg Subtype.val this
      simpa using h2.symm
    have hcomm' : a' * b' = b' * a' := Subtype.ext (by simpa using hcomm)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm']
  · have hKtop : K' ≤ K := by
      rwa [Subgroup.subgroupOf_eq_top] at htop
    exact le_antisymm hKK' hKtop

end Generic

end CFSG.Quasithin.H13.Ch4.J4KX

end
