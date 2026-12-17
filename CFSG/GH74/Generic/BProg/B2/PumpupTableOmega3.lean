module

public import CFSG.GH74.Generic.BProg.B2.PumpupTableL2
public import CFSG.LocalAnalysis.ComponentClassification.BurgoynePSLOrthData
import CFSG.GH74.Generic.S1.Exo.Q3HNoQ8L2

public section

namespace CFSG.GH74.Generic.BProg.B2.PumpupTableOmega3

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.Blueprint CFSG.Assembly.LowTwoRank Subgroup
  CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification CFSG.ComponentClassification.Burgoyne.PSL
  CFSG.GH74.Generic.BProg.B2.PumpupTableBasic CFSG.GH74.Generic.BProg.B2.PumpupTableL2
open scoped Matrix MatrixGroups

noncomputable def traceZeroSpecialImageEquiv (K : Type) [Field K] :
    ↥(traceZeroSpecialImage K) ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
  (QuotientGroup.quotientKerEquivRange (CatalogueBOrthogonal.traceZeroOrthogonalAction.comp
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K))).symm.trans
    (QuotientGroup.quotientMulEquivOfEq RankThree.PartTwo.Sec20.L3OddGroup.ker_traceZeroAction)

theorem lieModel_psl2_of_equiv {X : Type} [Group X] {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (h4 : 4 ≤ p ^ f) {F : Type} [Field F] [Finite F] (hF : Nat.card F = p ^ f)
    (e : X ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) : LieModel X .PSL 2 p f := by
  have hadm : StatedLieAdmissible .PSL 2 p f := by
    refine ⟨hp, hf, le_rfl, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
  exact Or.inl ⟨by decide, hadm, F, inferInstance, inferInstance, hF,
    ⟨e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 F)⟩⟩

section Certified


theorem false_of_psl2_component {N : Type} [Group N] [Finite N] {H L : Subgroup N} {t : N}
    (hs : ShapeInCent H t L) {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hL : LieModel ↥L .PSL 2 p f) :
    False := by
  obtain ⟨Z, _, hZo, hZn, hsh⟩ := hs.shape
  have hst := HarrisLit.N36.statedClassicalModel_of_lieModel' (Or.inl rfl) hL
  rcases hsh with h1 | h3 | h4 | h5
  · obtain ⟨ψ, hψ⟩ := q8_in_H_of_shape (le_refl L) hZn hZo (exists_q8_of_shape13 (Or.inl h1))
    exact CFSG.GH74.Generic.S1.Exo.no_q8_of_psl2_model hp hp2 hst ψ hψ
  · obtain ⟨ψ, hψ⟩ := q8_in_H_of_shape (le_refl L) hZn hZo (exists_q8_of_shape13 (Or.inr h3))
    exact CFSG.GH74.Generic.S1.Exo.no_q8_of_psl2_model hp hp2 hst ψ hψ
  · exact (rankCertified_in_H_of_shape (le_refl L) hZn
      (rankCertified_of_shape45 (Or.inl h4))).not_sectionalTwoRankLE
      (sectionalTwoRankLE_two_of_psl2_model hp2 hL)
  · exact (rankCertified_in_H_of_shape (le_refl L) hZn
      (rankCertified_of_shape45 (Or.inr h5))).not_sectionalTwoRankLE
      (sectionalTwoRankLE_two_of_psl2_model hp2 hL)

end Certified

end CFSG.GH74.Generic.BProg.B2.PumpupTableOmega3
