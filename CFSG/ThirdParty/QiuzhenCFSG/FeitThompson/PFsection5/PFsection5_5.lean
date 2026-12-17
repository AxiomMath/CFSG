module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_4
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection3.PFsection3_5
import CFSG.Mathlib.Data.Int.Init

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 5, Theorem (5.5)

This file isolates PF `(5.5)` as its own proof target.
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section5

universe v
universe u

/-! ## (5.5) -/

/--
Peterfalvi `(5.5)`: under Hypothesis `(5.2)`, any isometry `T₁` on `Z[X, X̄]`
which agrees with `T` on `Z[X - X̄]` sends `X` to a subset-sum of `R(X)`.
-/
@[expose] public def theorem_5_5_statement
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    (S : Finset (Section1.ClassFunction L))
    (T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (R : S → Finset (Section1.ClassFunction G)) : Prop :=
  hypothesis_5_2_setup_statement S →
    hypothesis_5_2_a_statement S →
      hypothesis_5_2_b_statement S T →
        hypothesis_5_2_c_statement S →
          hypothesis_5_2_d_statement S T R →
            hypothesis_5_2_e_statement S R →
              ∀ X : S,
                ∀ T1 : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G,
                  isCFLinearIsometryOnSpan
                      ({(X : Section1.ClassFunction L),
                        Section1.conjugateCharacter (X : Section1.ClassFunction L)} :
                        Finset (Section1.ClassFunction L)) T1 →
                    mapsIntegerSpanToVirtualCharacters
                        ({(X : Section1.ClassFunction L),
                          Section1.conjugateCharacter (X : Section1.ClassFunction L)} :
                          Finset (Section1.ClassFunction L)) T1 →
                      T1 ((X : Section1.ClassFunction L) -
                            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
                        T ((X : Section1.ClassFunction L) -
                            Section1.conjugateCharacter (X : Section1.ClassFunction L)) →
                        isSubsetSumOf (R X) (T1 (X : Section1.ClassFunction L))


public theorem theorem_5_5_core_on_pair
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    (S : Finset (Section1.ClassFunction L))
    (T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (R : S → Finset (Section1.ClassFunction G))
    (h52a : hypothesis_5_2_a_statement S)
    (h52c : hypothesis_5_2_c_statement S)
    (h52d : hypothesis_5_2_d_statement S T R)
    (X : S)
    (pair : Finset (Section1.ClassFunction L))
    (T1 : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (hpairX : integerSpan pair (X : Section1.ClassFunction L))
    (hpairDiff : integerSpan pair
      ((X : Section1.ClassFunction L) -
        Section1.conjugateCharacter (X : Section1.ClassFunction L)))
    (hIso : isCFLinearIsometryOnSpan pair T1)
    (hT1virt : mapsIntegerSpanToVirtualCharacters pair T1)
    (hagree :
      T1 ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        T ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L))) :
    isSubsetSumOf (R X) (T1 (X : Section1.ClassFunction L)) := by
  let Xbar : S := ⟨Section1.conjugateCharacter (X : Section1.ClassFunction L), (h52a X).1⟩
  rcases h52d X with ⟨hR, hTdiff⟩
  let μ : R X → Section1.ClassFunction G := fun a => (a : Section1.ClassFunction G)
  have hμorth :
      ∀ a b : R X,
        Section1.scalarProduct G (μ a) (μ b) = if a = b then 1 else 0 :=
    scalarProduct_eq_ite_of_signedOrthonormalFinset_pf54 hR
  have hμbasis :
      ∀ r : R X, Section1.evalCoeff μ (Section1.basisVector r) = μ r := by
    intro r
    ext g
    rw [Section1.evalCoeff, Finset.sum_eq_single r]
    · simp [Section1.basisVector]
    · intro s _hs hsr
      simp [Section1.basisVector, hsr]
    · intro hrFalse
      exact (hrFalse (Finset.mem_univ _)).elim
  have hT1Xvirt : Theory.Character.IsVirtualCharacter (T1 (X : Section1.ClassFunction L)) := by
    exact hT1virt _ hpairX
  let a : Section1.CoeffVector (R X) := fun r =>
    Classical.choose <|
      Section2.scalarProduct_isVirtualCharacter_eq_int
        hT1Xvirt
        (Section3.isVirtualCharacter_of_signedIrreducible_pf35 (hR.1 _ r.2))
  have ha :
      ∀ r : R X,
        Section1.scalarProduct G
            (T1 (X : Section1.ClassFunction L))
            (μ r) =
          (a r : ℂ) := by
    intro r
    exact Classical.choose_spec <|
      Section2.scalarProduct_isVirtualCharacter_eq_int
        hT1Xvirt
        (Section3.isVirtualCharacter_of_signedIrreducible_pf35 (hR.1 _ r.2))
  let Xbig : Section1.ClassFunction G := Section1.evalCoeff μ a
  let Y : Section1.ClassFunction G := Xbig - T1 (X : Section1.ClassFunction L)
  have hXbigspan : integerSpan (R X) Xbig := by
    refine ⟨a, rfl⟩
  have hYorth : orthogonalToFinset (R X) Y := by
    intro ψ hψ
    let r : R X := ⟨ψ, hψ⟩
    have hXbigCoeff :
        Section1.scalarProduct G Xbig (μ r) = (a r : ℂ) := by
      rw [← hμbasis r]
      dsimp [Xbig]
      calc
        Section1.scalarProduct G
            (Section1.evalCoeff μ a)
            (Section1.evalCoeff μ (Section1.basisVector r)) =
            (Section1.coeffDot a (Section1.basisVector r) : ℂ) := by
              simpa using
                scalarProduct_evalCoeff_eq_coeffDot_of_orthonormal_pf54
                  μ hμorth a (Section1.basisVector r)
        _ = (a r : ℂ) := by
              simp [Section1.coeffDot, Section1.basisVector]
    have hT1Coeff :
        Section1.scalarProduct G
            (T1 (X : Section1.ClassFunction L))
            (μ r) =
          (a r : ℂ) := ha r
    dsimp [Y]
    rw [scalarProduct_sub_left_pf53]
    simpa [μ] using sub_eq_zero.mpr (hXbigCoeff.trans hT1Coeff.symm)
  have hYXbigZero :
      Section1.scalarProduct G Y Xbig = 0 := by
    dsimp [Xbig]
    exact orthogonalToFinset_scalarProduct_evalCoeff_zero_pf54 μ
      (fun r => hYorth r.2) a
  have hXbigYZero :
      Section1.scalarProduct G Xbig Y = 0 :=
    scalarProduct_zero_swap_pf54 hYXbigZero
  have hXXbarZero :
      Section1.scalarProduct L
          (X : Section1.ClassFunction L)
          (Section1.conjugateCharacter (X : Section1.ClassFunction L)) = 0 := by
    exact h52c (χ := (X : Section1.ClassFunction L))
      (ψ := (Xbar : Section1.ClassFunction L)) X.2 Xbar.2
      (by simpa [Xbar] using (h52a X).2)
  let oneVec : Section1.CoeffVector (R X) := fun _ => 1
  have hsumEval :
      Section1.evalCoeff μ oneVec = Finset.sum (R X) fun φ => φ := by
    ext g
    simp [Section1.evalCoeff, μ, oneVec]
    simpa using
      (Finset.sum_attach (R X) fun c : Section1.ClassFunction G => c g)
  have hsourcePair :
      Section1.scalarProduct L
          (X : Section1.ClassFunction L)
          ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        Section1.scalarProduct L (X : Section1.ClassFunction L) (X : Section1.ClassFunction L) := by
    rw [scalarProduct_sub_right_pf53]
    simp [hXXbarZero]
  have hpairEval :
      Section1.scalarProduct L
          (X : Section1.ClassFunction L)
          ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        (Section1.coeffDot a oneVec : ℂ) := by
    calc
      Section1.scalarProduct L
          (X : Section1.ClassFunction L)
          ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        Section1.scalarProduct G
          (T1 (X : Section1.ClassFunction L))
          (T1 ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L))) := by
            symm
            exact hIso _ _ hpairX hpairDiff
      _ = Section1.scalarProduct G
            (T1 (X : Section1.ClassFunction L))
            (Section1.evalCoeff μ oneVec) := by
              rw [hagree, hTdiff, ← hsumEval]
      _ = (Section1.coeffDot a oneVec : ℂ) := by
            have hright :
                (∑ j : R X, (oneVec j : ℂ) • μ j) =
                  (fun g : G => ∑ j : R X, ((oneVec j : ℂ) • μ j) g) := by
              ext g
              simp
            rw [Section1.evalCoeff, hright, Section1.scalarProduct_fintype_sum_right]
            simp_rw [Section1.scalarProduct_smul_right, ha]
            simp [Section1.coeffDot, oneVec]
  have hcfX :
      cfNormSq (X : Section1.ClassFunction L) = (Section1.coeffDot a oneVec : ℝ) := by
    unfold cfNormSq
    rw [← hsourcePair, hpairEval]
    simp
  have hcfXbig :
      cfNormSq Xbig = (Section1.coeffDot a a : ℝ) := by
    unfold cfNormSq Xbig
    rw [scalarProduct_evalCoeff_eq_coeffDot_of_orthonormal_pf54 μ hμorth]
    simp
  have hcoeff_le :
      ((Section1.coeffDot a oneVec : ℤ) : ℝ) ≤ ((Section1.coeffDot a a : ℤ) : ℝ) := by
    have hsum :
        (∑ r : R X, (a r : ℝ)) ≤ ∑ r : R X, (a r : ℝ) * (a r : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro r _hr
      exact int_cast_le_sq_pf54 (a r)
    simpa [Section1.coeffDot, oneVec, Int.cast_sum, Int.cast_mul] using hsum
  have hXbig_ge :
      cfNormSq Xbig ≥ cfNormSq (X : Section1.ClassFunction L) := by
    linarith [hcfX, hcfXbig, hcoeff_le]
  have hT1Norm :
      cfNormSq (T1 (X : Section1.ClassFunction L)) =
        cfNormSq (X : Section1.ClassFunction L) := by
    have hIsoNorm := hIso (X : Section1.ClassFunction L) (X : Section1.ClassFunction L) hpairX hpairX
    simpa [cfNormSq] using congrArg Complex.re hIsoNorm
  have htargetNorm :
      cfNormSq (Xbig - Y) = cfNormSq Xbig + cfNormSq Y := by
    exact cfNormSq_sub_eq_add_of_orthogonal hXbigYZero hYXbigZero
  have hEq :
      T1 (X : Section1.ClassFunction L) = Xbig - Y := by
    dsimp [Y]
    ext g
    simp
  have hsumNorm :
      cfNormSq Xbig + cfNormSq Y = cfNormSq (X : Section1.ClassFunction L) := by
    calc
      cfNormSq Xbig + cfNormSq Y = cfNormSq (Xbig - Y) := by
        symm
        exact htargetNorm
      _ = cfNormSq (T1 (X : Section1.ClassFunction L)) := by
        rw [← hEq]
      _ = cfNormSq (X : Section1.ClassFunction L) := hT1Norm
  have hYnonneg : 0 ≤ cfNormSq Y := cfNormSq_nonneg Y
  have hYZeroNorm : cfNormSq Y = 0 := by
    linarith [hsumNorm, hXbig_ge, hYnonneg]
  have hYZero : Y = 0 := cfNormSq_eq_zero hYZeroNorm
  have hXbigEq : Xbig = T1 (X : Section1.ClassFunction L) := by
    simpa [hYZero] using hEq.symm
  have hcoeffEq :
      ((Section1.coeffDot a a : ℤ) : ℝ) = ((Section1.coeffDot a oneVec : ℤ) : ℝ) := by
    have hXbigNorm :
        cfNormSq Xbig = cfNormSq (X : Section1.ClassFunction L) := by
      calc
        cfNormSq Xbig = cfNormSq (T1 (X : Section1.ClassFunction L)) := by
          simp [hXbigEq]
        _ = cfNormSq (X : Section1.ClassFunction L) := hT1Norm
    linarith [hcfX, hcfXbig, hXbigNorm]
  let Esub : Finset (R X) := Finset.univ.filter fun r => a r = 1
  have hcoeff01 : ∀ r : R X, a r = 0 ∨ a r = 1 := by
    intro r
    have hcoeffEq' :
        (∑ s : R X, (a s : ℝ) * (a s : ℝ)) = ∑ s : R X, (a s : ℝ) := by
      simpa [Section1.coeffDot, oneVec, Int.cast_sum, Int.cast_mul] using hcoeffEq
    have hsumZero :
        ∑ s : R X, ((a s : ℝ) * (a s : ℝ) - (a s : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hcoeffEq']
      ring
    have hnonneg :
        ∀ s ∈ (Finset.univ : Finset (R X)),
          0 ≤ (a s : ℝ) * (a s : ℝ) - (a s : ℝ) := by
      intro s _hs
      exact int_cast_sq_sub_self_nonneg_pf54 (a s)
    have hzeroAll :
        ∀ s ∈ (Finset.univ : Finset (R X)),
          (a s : ℝ) * (a s : ℝ) - (a s : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsumZero
    have hz : (a r : ℝ) * (a r : ℝ) - (a r : ℝ) = 0 := hzeroAll r (by simp)
    have hfac : (a r : ℝ) * ((a r : ℝ) - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfac with hr0 | hr1
    · left
      exact_mod_cast hr0
    · right
      have hr1' : (a r : ℝ) = 1 := by
        linarith
      exact_mod_cast hr1'
  have hXbigSubset :
      Xbig = Finset.sum Esub fun r => (r : Section1.ClassFunction G) := by
    have ha_indicator :
        a = fun r => if r ∈ Esub then 1 else 0 := by
      funext r
      by_cases hr : r ∈ Esub
      · have har : a r = 1 := by
          simpa [Esub] using hr
        simp [hr, har]
      · have harnot : a r ≠ 1 := by
          simpa [Esub] using hr
        rcases hcoeff01 r with hr0 | hr1
        · simp [hr, hr0]
        · exact False.elim (harnot hr1)
    rw [show Xbig = Section1.evalCoeff μ a by rfl, ha_indicator]
    ext g
    simp [Section1.evalCoeff, Esub, μ, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro r _hr
    by_cases h : a r = 1 <;> simp [h]
  refine ⟨Esub.image (fun r : R X => (r : Section1.ClassFunction G)), ?_, ?_⟩
  · intro φ hφ
    rcases Finset.mem_image.mp hφ with ⟨r, _hr, rfl⟩
    exact r.2
  · calc
      T1 (X : Section1.ClassFunction L) = Xbig := hXbigEq.symm
      _ = Finset.sum Esub fun r => (r : Section1.ClassFunction G) := hXbigSubset
      _ = Finset.sum (Esub.image (fun r : R X => (r : Section1.ClassFunction G))) fun φ => φ := by
            symm
            exact Finset.sum_image
              (s := Esub)
              (g := fun r : R X => (r : Section1.ClassFunction G))
              (f := fun φ => φ)
              (by
                intro r _hr s _hs hrs
                exact Subtype.ext hrs)

public theorem theorem_5_5_core
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    (S : Finset (Section1.ClassFunction L))
    (T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (R : S → Finset (Section1.ClassFunction G))
    (h52a : hypothesis_5_2_a_statement S)
    (h52c : hypothesis_5_2_c_statement S)
    (h52d : hypothesis_5_2_d_statement S T R)
    (X : S)
    (T1 : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (hIso : isCFLinearIsometryOnSpan
        ({(X : Section1.ClassFunction L),
          Section1.conjugateCharacter (X : Section1.ClassFunction L)} :
          Finset (Section1.ClassFunction L)) T1)
    (hT1virt : mapsIntegerSpanToVirtualCharacters
        ({(X : Section1.ClassFunction L),
          Section1.conjugateCharacter (X : Section1.ClassFunction L)} :
          Finset (Section1.ClassFunction L)) T1)
    (hagree :
      T1 ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
        T ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L))) :
    isSubsetSumOf (R X) (T1 (X : Section1.ClassFunction L)) := by
  let pair : Finset (Section1.ClassFunction L) :=
    {(X : Section1.ClassFunction L),
      Section1.conjugateCharacter (X : Section1.ClassFunction L)}
  have hpairX : integerSpan pair (X : Section1.ClassFunction L) := by
    apply integerSpan_of_mem_pf54
    simp [pair]
  have hpairDiff :
      integerSpan pair
        ((X : Section1.ClassFunction L) -
          Section1.conjugateCharacter (X : Section1.ClassFunction L)) := by
    let xPair : pair := ⟨(X : Section1.ClassFunction L), by simp [pair]⟩
    let xbarPair : pair :=
      ⟨Section1.conjugateCharacter (X : Section1.ClassFunction L), by simp [pair]⟩
    refine ⟨Section1.signedBasisDifference 1 xbarPair xPair, ?_⟩
    ext g
    simpa [xPair, xbarPair, pair, Section1.signIntToComplex] using
      (congrArg (fun f : Section1.ClassFunction L => f g)
        (Section1.evalCoeff_signedBasisDifference
          (G := L) (J := pair)
          (mu := fun y : pair => (y : Section1.ClassFunction L))
          1 xbarPair xPair)).symm
  exact theorem_5_5_core_on_pair S T R h52a h52c h52d X pair T1
    hpairX hpairDiff hIso hT1virt hagree

public theorem theorem_5_5
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    (S : Finset (Section1.ClassFunction L))
    (T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G)
    (R : S → Finset (Section1.ClassFunction G)) :
    theorem_5_5_statement S T R := by
  intro _hsetup h52a _h52b h52c h52d _h52e X T1 hIso hT1virt hagree
  exact theorem_5_5_core S T R h52a h52c h52d X T1 hIso hT1virt hagree

end CFSG.Section5
