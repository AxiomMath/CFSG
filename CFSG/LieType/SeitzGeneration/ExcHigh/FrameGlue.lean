module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LieType.SeitzGeneration.ExcHigh

open CFSG.Open
open scoped commutatorElement

theorem not_le_normalizer_of_isQuasisimple {G : Type*} [Group G] [Finite G] {P X : Subgroup G}
    (hQ : CFSG.Open.IsQuasisimple ↥P)
    (hsolv : ∀ H : Subgroup G, H ≤ Subgroup.normalizer (X : Set G) →
      Group.IsSolvable ↥(H ⊓ X) → Group.IsSolvable ↥H)
    (hcard : Nat.card ↥X < Nat.card ↥P) : ¬ P ≤ Subgroup.normalizer (X : Set G) := by
  intro hPN
  have hnorm : ((P ⊓ X).subgroupOf P).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hn' : (n : G) ∈ P ⊓ X := hn
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · exact P.mul_mem (P.mul_mem g.2 (Subgroup.mem_inf.1 hn').1) (P.inv_mem g.2)
    · exact ((Subgroup.mem_normalizer_iff.1 (hPN g.2)) (n : G)).1 (Subgroup.mem_inf.1 hn').2
  have := hnorm
  rcases normal_central_or_top_of_isQuasisimple hQ ((P ⊓ X).subgroupOf P) with hc | ht
  · have hsolvPX : Group.IsSolvable ↥(P ⊓ X) := by
      refine Group.isSolvable_of_comm ?_
      intro a b
      have ha : (a : G) ∈ P := (Subgroup.mem_inf.1 a.2).1
      have hac : (⟨a, ha⟩ : ↥P) ∈ Subgroup.center ↥P :=
        hc (Subgroup.mem_subgroupOf.2 a.2)
      have hb : (b : G) ∈ P := (Subgroup.mem_inf.1 b.2).1
      have h := (Subgroup.mem_center_iff.1 hac) ⟨b, hb⟩
      exact Subtype.ext (congrArg Subtype.val h).symm
    have hsP : Group.IsSolvable ↥P := hsolv P hPN hsolvPX
    have := hsP
    have hsub : Subsingleton ↥P := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      exact (ne_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := ↥P))) hQ.1
    have hPbot : P ≤ X := by
      intro g hg
      have h1 : (⟨g, hg⟩ : ↥P) = 1 := Subsingleton.elim _ _
      have h2 : g = 1 := congrArg Subtype.val h1
      rw [h2]
      exact X.one_mem
    exact absurd (Subgroup.card_le_of_le hPbot) (not_le.2 hcard)
  · have hPX : P ≤ X := by
      intro g hg
      have hmem : (⟨g, hg⟩ : ↥P) ∈ (P ⊓ X).subgroupOf P := by
        rw [ht]
        exact Subgroup.mem_top _
      exact (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hmem)).2
    exact absurd (Subgroup.card_le_of_le hPX) (not_le.2 hcard)

def commProd {G : Type*} [Group G] (A F : Subgroup G)
    (hc : ∀ a ∈ A, ∀ f ∈ F, a * f = f * a) : Subgroup G where
  carrier := {x | ∃ a ∈ A, ∃ f ∈ F, x = a * f}
  mul_mem' := by
    rintro _ _ ⟨a, ha, f, hf, rfl⟩ ⟨b, hb, g, hg, rfl⟩
    refine ⟨a * b, A.mul_mem ha hb, f * g, F.mul_mem hf hg, ?_⟩
    have hfb : f * b = b * f := (hc b hb f hf).symm
    calc a * f * (b * g) = a * (f * b) * g := by group
      _ = a * (b * f) * g := by rw [hfb]
      _ = a * b * (f * g) := by group
  one_mem' := ⟨1, A.one_mem, 1, F.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, f, hf, rfl⟩
    refine ⟨a⁻¹, A.inv_mem ha, f⁻¹, F.inv_mem hf, ?_⟩
    have hcomm : a⁻¹ * f⁻¹ = f⁻¹ * a⁻¹ := (Commute.inv_inv (hc a ha f hf)).eq
    rw [mul_inv_rev]
    exact hcomm.symm

theorem sup_eq_commProd {G : Type*} [Group G] (A F : Subgroup G)
    (hc : ∀ a ∈ A, ∀ f ∈ F, a * f = f * a) : A ⊔ F = commProd A F hc := by
  refine le_antisymm (sup_le (fun a ha => ⟨a, ha, 1, F.one_mem, by simp⟩)
    (fun f hf => ⟨1, A.one_mem, f, hf, by simp⟩)) ?_
  rintro x ⟨a, ha, f, hf, rfl⟩
  exact mul_mem ((le_sup_left : A ≤ A ⊔ F) ha) ((le_sup_right : F ≤ A ⊔ F) hf)

end CFSG.LieType.SeitzGeneration.ExcHigh
