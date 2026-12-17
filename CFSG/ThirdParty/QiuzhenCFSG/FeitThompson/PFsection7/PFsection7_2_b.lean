module

import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.PFsection2_7_11
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection7.PFsection7_2_a
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection7.PFsection7_1

namespace CFSG
end CFSG
open CFSG

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section7

universe v
universe u

@[expose] public def theorem_7_2_b_statement
    {G : Type u} [Group G] [Finite G]
    (A : Set G) (L : Subgroup G) (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L) : Prop :=
  hypothesis_7_1_statement A L H →
    ∀ χ : Section1.ClassFunction G,
      Section1.IsClassFunction χ →
        Section5.cfNormSq (dadeProjectionOn A L H χ) ≤ Section5.cfNormSq χ ∧
          (Section5.cfNormSq (dadeProjectionOn A L H χ) = Section5.cfNormSq χ ↔
            ∃ α : Section1.ClassFunction L,
              Section2.CFOn L A α ∧
                χ = Section2.dadeTransform H hAL α)


public theorem theorem_7_2_b
    {G : Type u} [Group G] [Finite G]
    (A : Set G) (L : Subgroup G) (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L) :
    theorem_7_2_b_statement A L H hAL := by
  intro h71 χ hχclass
  let ρ : Section1.ClassFunction L := dadeProjectionOn A L H χ
  let τρ : Section1.ClassFunction G := Section2.dadeTransform H hAL ρ
  let r : Section1.ClassFunction G := χ - τρ
  have hρ : Section2.CFOn L A ρ :=
    dadeProjectionOn_CFon_pf72 h71 hAL χ hχclass
  have hiso : Section1.scalarProduct G τρ τρ = Section1.scalarProduct L ρ ρ := by
    exact (Section2.theorem_2_6 A L H h71 hAL).1 ρ ρ hρ hρ
  have hagree : ∀ ⦃a : G⦄, (ha : a ∈ A) →
      ρ ⟨a, hAL a ha⟩ = Section2.dadeAveragingFunction L H χ ⟨a, hAL a ha⟩ := by
    intro a ha
    simp [ρ, dadeProjectionOn, dadeProjection, ha]
  have hinner : Section1.scalarProduct G τρ χ = Section1.scalarProduct L ρ ρ := by
    have h27 := Section2.proposition_2_7 A L H h71 hAL ρ χ hρ hχclass ρ hρ.1 hagree
    simpa [τρ] using h27.1
  have horth : Section1.scalarProduct G τρ r = 0 := by
    dsimp [r]
    rw [Section12.scalarProduct_sub_right_pf12, hinner, hiso, sub_self]
  have horth' : Section1.scalarProduct G r τρ = 0 := by
    rw [← Section1.scalarProduct_star_swap]
    simp [horth]
  have hτnorm : Section5.cfNormSq τρ = Section5.cfNormSq ρ := by
    unfold Section5.cfNormSq
    exact congrArg Complex.re hiso
  have hχ_decomp : χ = τρ + r := by
    ext g
    simp [r]
  have hnorm_decomp : Section5.cfNormSq χ = Section5.cfNormSq ρ + Section5.cfNormSq r := by
    rw [hχ_decomp, Section5.cfNormSq_add_eq_add_of_orthogonal horth horth', hτnorm]
  constructor
  · rw [hnorm_decomp]
    exact le_add_of_nonneg_right (Section5.cfNormSq_nonneg r)
  · constructor
    · intro heq
      have hrnorm : Section5.cfNormSq r = 0 := by
        nlinarith [Section5.cfNormSq_nonneg r]
      have hrzero : r = 0 := Section5.cfNormSq_eq_zero hrnorm
      refine ⟨ρ, hρ, ?_⟩
      dsimp [r] at hrzero
      ext g
      have hg := congrArg (fun f : Section1.ClassFunction G => f g) hrzero
      simpa [sub_eq_zero] using hg
    · rintro ⟨α, hα, hχ⟩
      have hρ_eq : ρ = α := by
        ext a
        by_cases ha : (a : G) ∈ A
        · simp [ρ, hχ, dadeProjectionOn, ha, theorem_7_2_a A L H hAL h71 α hα a ha]
        · simp [ρ, hχ, dadeProjectionOn, ha, hα.2 a ha]
      have hχnorm : Section5.cfNormSq χ = Section5.cfNormSq α := by
        rw [hχ]
        unfold Section5.cfNormSq
        exact congrArg Complex.re ((Section2.theorem_2_6 A L H h71 hAL).1 α α hα hα)
      change Section5.cfNormSq ρ = Section5.cfNormSq χ
      rw [hρ_eq, hχnorm]

end CFSG.Section7
