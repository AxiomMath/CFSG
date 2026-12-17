module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.PFsection4_4
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_2
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_5
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_6
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.HallSubgroups.Core

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 4: Theorem (4.5)
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section4Scratch
universe u
universe v
open Section1 Section2 Section3 Section4

/-! ## (4.5) -/

@[expose] public def theorem_4_5_a_statement
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L)
    {I J : Type*} [Fintype I] [Fintype J]
    (piChar : I → J → ClassFunction L)
    (xChar : J → ClassFunction K) : Prop :=
  (∀ i j, Section1.subgroupRestriction K (piChar i j) = xChar j) ∧
    (∀ j, Section1.IsIrreducibleCharacterOnGroup (xChar j)) ∧
    ∀ j, Section1.inducedCF K (xChar j) = piColumn piChar j

@[expose] public def theorem_4_5_b_statement
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L)
    {I J : Type*} [Fintype I] [Fintype J]
    (piChar : I → J → ClassFunction L)
    (xChar : J → ClassFunction K) : Prop :=
  (∀ X : ClassFunction K,
      Section1.IsIrreducibleCharacterOnGroup X →
        X ∉ Set.range xChar →
          Section1.IsIrreducibleCharacterOnGroup (Section1.inducedCF K X) ∧
            Section1.inducedCF K X ∉ Set.range (fun p : I × J => piChar p.1 p.2)) ∧
    ∀ ψ : ClassFunction L,
      Section1.IsIrreducibleCharacterOnGroup ψ →
        ψ ∈ Set.range (fun p : I × J => piChar p.1 p.2) ∨
          ∃ X : ClassFunction K,
            Section1.IsIrreducibleCharacterOnGroup X ∧
              X ∉ Set.range xChar ∧
                ψ = Section1.inducedCF K X

@[expose] public def theorem_4_5_statement
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L)
    {I J : Type*} [Fintype I] [Fintype J]
    (piChar : I → J → ClassFunction L) : Prop :=
  ∃ xChar : J → ClassFunction K,
    theorem_4_5_a_statement K piChar xChar ∧
      theorem_4_5_b_statement K piChar xChar

end CFSG.Section4Scratch

end

namespace CFSG.Section5
universe u

public theorem degree_entry_eq_of_equal_degree_column_pf53
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L)
    {I J : Type*} [Fintype I] [Fintype J]
    (piChar : I → J → Section1.ClassFunction L)
    (xChar : J → Section1.ClassFunction K)
    (h45a : Section4Scratch.theorem_4_5_a_statement K piChar xChar)
    {i : I} {j k : J}
    (hdegCol :
      Section1.degree (Section4Scratch.piColumn piChar j) =
        Section1.degree (Section4Scratch.piColumn piChar k)) :
    Section1.degree (piChar i j) = Section1.degree (piChar i k) := by
  rcases h45a with ⟨hres, _hirrX, hindX⟩
  have hidxC : (Subgroup.index K : ℂ) ≠ 0 := by
    exact_mod_cast Subgroup.index_ne_zero_of_finite (G := L) (H := K)
  have hdegX :
      Section1.degree (xChar j) = Section1.degree (xChar k) := by
    have hmul :
        (Subgroup.index K : ℂ) * Section1.degree (xChar j) =
          (Subgroup.index K : ℂ) * Section1.degree (xChar k) := by
      calc
        (Subgroup.index K : ℂ) * Section1.degree (xChar j)
            = Section1.degree (Section4Scratch.piColumn piChar j) := by
                rw [← hindX j]
                simpa using (Section1.degree_inducedClassFunction K (xChar j)).symm
        _ = Section1.degree (Section4Scratch.piColumn piChar k) := hdegCol
        _ = (Subgroup.index K : ℂ) * Section1.degree (xChar k) := by
              rw [← hindX k]
              simpa using Section1.degree_inducedClassFunction K (xChar k)
    exact mul_left_cancel₀ hidxC hmul
  have hresj := congrFun (hres i j) 1
  have hresk := congrFun (hres i k) 1
  calc
    Section1.degree (piChar i j) = Section1.degree (xChar j) := by
      simpa [Section1.degree, Section1.subgroupRestriction] using hresj
    _ = Section1.degree (xChar k) := hdegX
    _ = Section1.degree (piChar i k) := by
      simpa [Section1.degree, Section1.subgroupRestriction] using hresk.symm

end CFSG.Section5
