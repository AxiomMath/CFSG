module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherTightEmbeddingData

namespace CFSG.ComponentClassification.RankTwoOddLie
open Subgroup
open CFSG.ABGLocalTools
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.RankTwoSporadic.J2End.isSylowOf_conj [Finite G] {P K : Subgroup G} (h : IsSylowOf 2 P K) (g : G) :
    IsSylowOf 2 (rightConjugate P g) (rightConjugate K g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Quasithin.H13.NQBlock.isSylowOf_map' h (MulAut.conj g⁻¹).toMonoidHom

end CFSG.ComponentClassification.RankTwoOddLie
