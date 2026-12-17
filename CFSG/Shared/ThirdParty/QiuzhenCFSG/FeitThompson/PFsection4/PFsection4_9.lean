module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.PFsection4_10
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.PFsection4_9

namespace CFSG.Section4Scratch
universe u v
open CFSG
open scoped BigOperators
open Section1
open Section2
open Section3
open Section4
open _root_.CFSG.Section4Scratch

public theorem theorem_4_10_formula_pf45
    {L : Type u} [Group L] [Finite L]
    {G : Type v} [Group G] [Finite G]
    {W : Subgroup L}
    {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (W1 W2 : Subgroup L)
    (i0 : I) (j0 : J)
    (ω : I → J → ClassFunction W)
    (σL : ClassFunction W →ₗ[ℂ] ClassFunction L)
    (σ : ClassFunction W →ₗ[ℂ] ClassFunction G)
    (piChar : I → J → ClassFunction L)
    (deltaSign : J → ℂ)
    (τ : ClassFunction L →ₗ[ℂ] ClassFunction G)
    (hω : Section3.notation_3_3_statement W1 W2 W I J i0 j0 ω)
    (h43b : Section4.theorem_4_3_b_statement
      W1 W2 W I J i0 j0 ω σL piChar deltaSign hω)
    (hτσ : tau_agrees_on_cyclicTI_induced_statement W1 W2 W σ τ) :
    theorem_4_10_statement i0 j0 ω σ piChar deltaSign τ := by
  have h43b' := h43b
  intro i j
  rcases h43b with ⟨_hσmapL, _hsign, _hirr, _hdistinct, hind, _hSigmaL⟩
  have hδ0 : deltaSign j0 = 1 :=
    (Section4.proposition_4_4_base
      (W1 := W1) (W2 := W2) (W := W)
      (I := I) (J := J) (i0 := i0) (j0 := j0)
      (ω := ω) (σ := σL) (piChar := piChar) (deltaSign := deltaSign)
      hω h43b').1
  let α : ClassFunction W := Section3.alphaIJ W i0 j0 ω i j
  have hα : Section2.CFOn W (Section3.cyclicTISet W1 W2 W) α :=
    Section3.alphaIJ_CFOn_cyclicTISet W1 W2 W I J i0 j0 ω hω i j
  have hbeta :
      deltaSign j • piChar i j - deltaSign j • piChar i0 j - piChar i j0 + piChar i0 j0 =
        Section1.inducedCF W α := by
    calc
      deltaSign j • piChar i j - deltaSign j • piChar i0 j - piChar i j0 + piChar i0 j0
          = deltaSign j • (piChar i j - piChar i0 j) -
              deltaSign j0 • (piChar i j0 - piChar i0 j0) := by
                simp [hδ0, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = Section1.inducedCF W (ω i j - ω i0 j) -
            Section1.inducedCF W (ω i j0 - ω i0 j0) := by
              rw [hind i j, hind i j0]
      _ = Section1.inducedCFLinear W
            ((ω i j - ω i0 j) - (ω i j0 - ω i0 j0)) := by
              rw [LinearMap.map_sub, Section1.inducedCFLinear_apply,
                Section1.inducedCFLinear_apply]
      _ = Section1.inducedCF W α := by
            rw [Section1.inducedCFLinear_apply]
            simp [α, Section3.alphaIJ, hω.principal, sub_eq_add_neg,
              add_assoc, add_left_comm, add_comm]
  calc
    τ (deltaSign j • piChar i j - deltaSign j • piChar i0 j - piChar i j0 + piChar i0 j0)
        = τ (Section1.inducedCF W α) := by rw [hbeta]
    _ = σ α := hτσ α hα
    _ = (σ (ω i j) - σ (ω i0 j)) - (σ (ω i j0) - σ (ω i0 j0)) := by
          simp [α, Section3.alphaIJ, hω.principal, sub_eq_add_neg,
            add_assoc, add_left_comm, add_comm]

end CFSG.Section4Scratch
