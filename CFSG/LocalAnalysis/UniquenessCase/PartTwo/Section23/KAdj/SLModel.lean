module

public import CFSG.ClassicalInvolution.WeakCT.Blocks
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE

open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalInvolution.WeakCT CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD
open CFSG.Open

abbrev slMat {k : ℕ} {K : Type} [Field K] (g : ↥(StatedSL k K)) : Matrix (Fin k) (Fin k) K :=
  ((g : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)

@[expose] def slTorusDiag (k : ℕ) {K : Type} [Field K] (c : K) : Fin k → K :=
  fun i => if (i : ℕ) = 0 then c else if (i : ℕ) = 1 then c⁻¹ else 1

@[expose] def slAlphaCuts (k : ℕ) : Set ℕ := {i | 2 ≤ i ∧ i < k}

@[expose] noncomputable def slU (k : ℕ) (K : Type) [Field K] : Subgroup ↥(StatedSL k K) :=
  (LinearFlag.unitriangular k K).map (specialLinearGroupEquivStatedSL k K).toMonoidHom

@[expose] noncomputable def slQAlpha (k : ℕ) (K : Type) [Field K] : Subgroup ↥(StatedSL k K) :=
  (LinearFlag.flagStabilizer k K (slAlphaCuts k)).map
    (specialLinearGroupEquivStatedSL k K).toMonoidHom

abbrev slQZero (k : ℕ) [NeZero k] (K : Type) [Field K] : Subgroup ↥(StatedSL k K) :=
  lineStab (StatedSL k K) (Pi.single 0 1)

@[expose] noncomputable def slRootEmb (k : ℕ) (hk : 3 ≤ k) (K : Type) [Field K] :
    Matrix.SpecialLinearGroup (Fin 2) K →* ↥(StatedSL k K) :=
  (specialLinearGroupEquivStatedSL k K).toMonoidHom.comp (blockSL K k 2 1 (by omega))

@[expose] noncomputable def slRoot (k : ℕ) (hk : 3 ≤ k) (K : Type) [Field K] :
    Subgroup ↥(StatedSL k K) :=
  (slRootEmb k hk K).range

theorem slRootEmb_injective {k : ℕ} (hk : 3 ≤ k) {K : Type} [Field K] :
    Function.Injective (slRootEmb k hk K) :=
  (specialLinearGroupEquivStatedSL k K).injective.comp (blockSL_injective _)

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.Open
open CFSG.Assembly.LowTwoRank
open Matrix
variable {k : ℕ} {K : Type} [Field K]

public lemma slMat_eq_symm_B01 (g : ↥(StatedSL k K)) :
    slMat g =
      (((specialLinearGroupEquivStatedSL k K).symm g :
          Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K) := by
  conv_lhs => rw [← MulEquiv.apply_symm_apply (specialLinearGroupEquivStatedSL k K) g]
  exact specialLinearGroupEquivStatedSL_coe k K _

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.LocalAnalysis.ComponentInitial
open Matrix
variable {k : ℕ} {K : Type} [Field K]

public lemma map_flagSpace_eq_iff_B01 {M : Matrix (Fin k) (Fin k) K} (hM : IsUnit M) (c : ℕ) :
    (LinearFlag.flagSpace k K c).map M.mulVecLin = LinearFlag.flagSpace k K c ↔
      ∀ i j : Fin k, c ≤ (i : ℕ) → (j : ℕ) < c → M i j = 0 := by
  constructor
  · intro h i j hic hjc
    have he : (Pi.single j (1 : K) : Fin k → K) ∈ LinearFlag.flagSpace k K c := by
      rw [LinearFlag.mem_flagSpace]
      intro m hm
      rw [Pi.single_eq_of_ne (by rintro rfl; omega : m ≠ j)]
    have hmem : M *ᵥ (Pi.single j (1 : K) : Fin k → K) ∈ LinearFlag.flagSpace k K c := by
      rw [← h]
      exact Submodule.mem_map_of_mem he
    have hz := (LinearFlag.mem_flagSpace.mp hmem) i hic
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hz
  · intro h
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro x ⟨v, hv, rfl⟩
      rw [LinearFlag.mem_flagSpace]
      intro i hi
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_eq_zero fun j _ => by
        by_cases hjc : (j : ℕ) < c
        · rw [h i j hi hjc, zero_mul]
        · rw [LinearFlag.mem_flagSpace.mp hv j (not_lt.mp hjc), mul_zero]
    · exact (Submodule.equivMapOfInjective M.mulVecLin
        (Matrix.mulVec_injective_iff_isUnit.mpr hM) (LinearFlag.flagSpace k K c)).finrank_eq.symm

end CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
