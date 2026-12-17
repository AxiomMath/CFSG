module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.PFsection2_6

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 2, Propositions (2.7)-(2.11)

This file exports Peterfalvi Section 2 items (2.7) through (2.11) in a
separate module, reusing the proven helper lemmas from `PFsection2_6`.

No BG result is imported here.
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section2

universe u
open Section1 Section2

public theorem CFOn_mono
    {G : Type u} [Group G]
    {L : Subgroup G}
    {A B : Set G}
    {α : Section1.ClassFunction L}
    (hAB : A ⊆ B)
    (hα : CFOn L A α) :
    CFOn L B α := by
  refine ⟨hα.1, ?_⟩
  intro l hlB
  exact hα.2 l (fun hlA => hlB (hAB hlA))

public theorem dadeTransform_eq_inducedCF_of_coset_constancy_on_support
    {G : Type u} [Group G] [Finite G]
    (A B : Set G) (L : Subgroup G) [Finite L] (H : G → Subgroup G)
    (hBA : B ⊆ A)
    (h : Hypothesis2 A L H) (hAL : ∀ a : G, a ∈ A → a ∈ L)
    (α : Section1.ClassFunction L)
    (hα : CFOn L B α)
    (hconst : ∀ χ : Theory.Character.ConjClassFunction G,
      Theory.Character.IsIrreducibleConjCharacter χ →
        ∀ ⦃a h0 : G⦄, a ∈ B → h0 ∈ H a →
          Section1.ofConjClassFunction χ (a * h0) =
            Section1.ofConjClassFunction χ a) :
    dadeTransform H hAL α = Section1.inducedCF L α := by
  classical
  let χfun : Theory.Character.ConjClassFunction G → Section1.ClassFunction G :=
    fun χ => Section1.ofConjClassFunction χ
  have hαA : CFOn L A α := CFOn_mono hBA hα
  have hDadeclass :
      Section1.IsClassFunction (dadeTransform H hAL α) :=
    dadeTransform_isClassFunction_of_CFOn A L H h hAL α hαA
  have hIndclass : Section1.IsClassFunction (Section1.inducedCF L α) :=
    Section1.inducedCF_isClassFunction L α
  apply Section1.classFunction_eq_of_inner_irreducible
    (phi := dadeTransform H hAL α)
    (psi := Section1.inducedCF L α) hDadeclass hIndclass
  intro chi hchi
  have havg_restrict :
      Section1.scalarProduct L α
          (dadeAveragingFunction L H (χfun chi)) =
        Section1.scalarProduct L α
          (Section1.subgroupRestriction L (χfun chi)) := by
    exact scalarProduct_right_congr_on_left_support
      (A := {l : L | (l : G) ∈ B}) (φ := α)
      (ψ := dadeAveragingFunction L H (χfun chi))
      (χ := Section1.subgroupRestriction L (χfun chi))
      (by
        intro l hlB
        exact hα.2 l hlB)
      (by
        intro l hlB
        let : Fintype (H (l : G)) := Fintype.ofFinite (H (l : G))
        have hsum :
            (∑ x : H (l : G), χfun chi ((l : G) * (x : G))) =
              (Nat.card (H (l : G)) : ℂ) * χfun chi (l : G) := by
          calc
            (∑ x : H (l : G), χfun chi ((l : G) * (x : G))) =
                ∑ _x : H (l : G), χfun chi (l : G) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              exact hconst chi hchi hlB x.property
            _ = (Nat.card (H (l : G)) : ℂ) * χfun chi (l : G) := by
              simp [Finset.card_univ]
        have hcard_ne : (Nat.card (H (l : G)) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.card_pos (α := H (l : G))).ne'
        have havg :
            dadeAveragingFunction L H (χfun chi) l =
              χfun chi (l : G) := by
          unfold dadeAveragingFunction
          have hmul :
              (Nat.card (H (l : G)) : ℂ)⁻¹ *
                  ∑ x : H (l : G), χfun chi ((l : G) * (x : G)) =
                (Nat.card (H (l : G)) : ℂ)⁻¹ *
                  ((Nat.card (H (l : G)) : ℂ) * χfun chi (l : G)) := by
            exact congrArg (fun z : ℂ =>
              (Nat.card (H (l : G)) : ℂ)⁻¹ * z) hsum
          rw [hmul]
          field_simp [hcard_ne]
        simpa [Section1.subgroupRestriction] using havg)
  calc
    Theory.Character.classFunctionInner
        (Section1.toConjClassFunction
          (dadeTransform H hAL α) hDadeclass) chi
        = Section1.scalarProduct G (dadeTransform H hAL α)
            (χfun chi) := by
            simpa using
              (Section1.representation_inner_toConjClassFunction_right
                (phi := dadeTransform H hAL α)
                (hphi := hDadeclass) chi)
    _ = Section1.scalarProduct L α
        (dadeAveragingFunction L H (χfun chi)) := by
          exact theorem_2_6_inner_product_core
            A L H h hAL α (χfun chi) hαA
            (Section1.ofConjClassFunction_isClassFunction chi)
    _ = Section1.scalarProduct L α
        (Section1.subgroupRestriction L (χfun chi)) := havg_restrict
    _ = Section1.scalarProduct G (Section1.inducedCF L α) (χfun chi) := by
          symm
          exact Section1.scalarProduct_inducedCF_left L α (χfun chi)
            (Section1.ofConjClassFunction_isClassFunction chi)
    _ = Theory.Character.classFunctionInner
        (Section1.toConjClassFunction
          (Section1.inducedCF L α) hIndclass) chi := by
          symm
          simpa using
            (Section1.representation_inner_toConjClassFunction_right
              (phi := Section1.inducedCF L α)
              (hphi := hIndclass) chi)

public theorem dadeTransform_eq_inducedCF_of_trivial_signalizer_on_support
    {G : Type u} [Group G] [Finite G]
    (A B : Set G) (L : Subgroup G) [Finite L] (H : G → Subgroup G)
    (hBA : B ⊆ A)
    (h : Hypothesis2 A L H) (hAL : ∀ a : G, a ∈ A → a ∈ L)
    (α : Section1.ClassFunction L)
    (hα : CFOn L B α)
    (htriv : ∀ ⦃a h0 : G⦄, a ∈ B → h0 ∈ H a → h0 = 1) :
    dadeTransform H hAL α = Section1.inducedCF L α := by
  exact dadeTransform_eq_inducedCF_of_coset_constancy_on_support
    A B L H hBA h hAL α hα
    (by
      intro χ _hχ a h0 ha hh0
      have hh01 : h0 = 1 := htriv ha hh0
      simp [hh01])


end CFSG.Section2
