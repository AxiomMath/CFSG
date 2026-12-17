module

public import CFSG.GroupTheory.ABGLocalTools.OddInvolution
public import CFSG.LocalAnalysis.ABGTheoremB.TotallyInverted.Statements
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

omit [Finite G] in
public theorem comp_two_eq (U : Subgroup G) : comp σ U 2 = fourInverted U (σ.x * σ.x₂) σ.x := by
  ext u
  simp only [comp, fourInverted, Set.mem_ofPred_eq]
  rw [comm_iff_conj]
  rfl

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

omit [Finite G] in
public theorem comp_zero_eq (U : Subgroup G) : comp σ U 0 = fourInverted U σ.x σ.x₂ := by
  ext u
  simp only [comp, fourInverted, Set.mem_ofPred_eq]
  rw [comm_iff_conj]
  rfl

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy
