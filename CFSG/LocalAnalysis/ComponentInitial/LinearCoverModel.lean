module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import CFSG.Blueprint.Catalog
public import CFSG.Adapters.ProjectiveSpecialLinear

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearCover

open Matrix LinearFlag

@[expose] def projectiveSpecialLinearEquivProjectiveSL (n : ℕ) (K : Type*) [Field K] :
    ProjectiveSpecialLinearGroup (Fin n) K ≃* projectiveSL n K :=
  QuotientGroup.quotientMulEquivOfEq (scalars_eq_center n K).symm

theorem scalars_two_eq_bot (K : Type*) [Field K] [CharP K 2] : scalars 2 K = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨c, hc, hA⟩
  rw [Subgroup.mem_bot]
  have hc1 : (c : K) = 1 := by
    have h : ((c : K) - 1) ^ 2 = 0 := by
      have h2 : (c : K) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
      linear_combination h2 + (1 - (c : K)) * (CharP.cast_eq_zero K 2)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
  apply Subtype.ext
  change (A : Matrix (Fin 2) (Fin 2) K) = 1
  rw [hA, hc1, map_one]

@[expose] def projectiveSLTwoEquivSL (K : Type*) [Field K] [CharP K 2] :
    projectiveSL 2 K ≃* SpecialLinearGroup (Fin 2) K :=
  (QuotientGroup.quotientMulEquivOfEq (scalars_two_eq_bot K)).trans
    (QuotientGroup.quotientBot)

end LinearCover

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.AGLEmbedding.ParabAutIrr
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped commutatorElement
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.Quasithin.SteinbergBY.exists_projectiveSL_of_statedPSL {Y : Type} [Group Y] {n f : ℕ}
    (h : StatedClassicalModel Y .PSL n 2 f) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ f ∧
      Nonempty (Y ≃* projectiveSL n K) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  exact ⟨K, inferInstance, inferInstance, hK, ⟨(e.trans
    (projectiveSpecialLinearGroupEquivStatedProj n K).symm).trans
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL n K)⟩⟩

end CFSG.AGLEmbedding.ParabAutIrr

namespace CFSG.StandardType.SCFourCover
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem slScalar_eq_one_of_pow_two_pow [CharP K 2] {d k : ℕ}
    {g : SpecialLinearGroup (Fin d) K} (hg : g ∈ scalars d K) (hgk : g ^ 2 ^ k = 1) : g = 1 := by
  obtain ⟨c, -, hc⟩ := mem_scalars.mp hg
  ext i j
  have hpow := Matrix.SpecialLinearGroup.coe_pow g (2 ^ k)
  rw [hgk, Matrix.SpecialLinearGroup.coe_one, hc, scalar_apply, diagonal_pow] at hpow
  have h4 := congrArg (fun M : Matrix (Fin d) (Fin d) K => M i i) hpow
  simp only [one_apply_eq, diagonal_apply_eq, Pi.pow_apply] at h4
  have hc1 : (c : K) = 1 := iterateFrobenius_inj (R := K) (p := 2) (n := k) (by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← h4, one_pow])
  rw [hc, hc1, map_one]
  rfl

end CFSG.StandardType.SCFourCover

namespace CFSG.Quasithin.H13.OddSyl
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
variable {S : Type} [Group S]

public theorem exists_projectiveSL_of_psl_two_one {n : ℕ} (hm : StatedClassicalModel S .PSL n 2 1) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), Nat.card k = 2 ∧
      Nonempty (S ≃* LinearFlag.projectiveSL n k) := by
  obtain ⟨-, K, hF, hfin, hK, ⟨e⟩⟩ := hm
  exact ⟨K, hF, hfin, by rw [hK, pow_one], ⟨e.trans
    ((projectiveSpecialLinearGroupEquivStatedProj n K).symm.trans
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL n K))⟩⟩

end CFSG.Quasithin.H13.OddSyl

namespace CFSG.LocalAnalysis.ComponentInitial.LinearCover
open Subgroup
open Matrix
open LinearFlag
open scoped commutatorElement

public theorem _root_.CFSG.SeitzReduction.OmegaPilot.scalars_four_eq_bot_of_charTwo (K : Type*) [Field K] [CharP K 2] : scalars 4 K = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨c, hc, hA⟩
  rw [Subgroup.mem_bot]
  have hc1 : (c : K) = 1 := by
    have h : ((c : K) - 1) ^ 4 = 0 := by
      have h4 : (c : K) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
      linear_combination h4 + (-2 * (c : K) ^ 3 + 3 * (c : K) ^ 2 - 2 * (c : K) + 1) *
        (CharP.cast_eq_zero K 2)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
  apply Subtype.ext
  change (A : Matrix (Fin 4) (Fin 4) K) = 1
  rw [hA, hc1, map_one]

end CFSG.LocalAnalysis.ComponentInitial.LinearCover
