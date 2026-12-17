module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherParabolicData
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagData

public section

namespace CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

open Matrix CFSG.Assembly.LowTwoRank SymplecticFlag

variable (r : ℕ) (K : Type) [Field K]

abbrev spScalars : Subgroup (StatedSp r K) :=
  (StatedScalars (Fin r ⊕ Fin r) K).subgroupOf (StatedSp r K)

@[expose] def projStabilizer (W : Submodule K (Fin r ⊕ Fin r → K)) :
    Subgroup (StatedProj (StatedSp r K)) :=
  (stabilizer r K W).map (proj r K)

@[expose] def flagStabilizer (I : Set ℕ) : Subgroup (StatedSp r K) :=
  ⨅ i ∈ I, stabilizer r K (flag r K i)

variable {r K}

theorem mem_flagStabilizer {I : Set ℕ} {g : StatedSp r K} :
    g ∈ flagStabilizer r K I ↔ ∀ i ∈ I, g ∈ stabilizer r K (flag r K i) := by
  simp only [flagStabilizer, Subgroup.mem_iInf]

theorem ker_proj : (proj r K).ker = spScalars r K :=
  QuotientGroup.ker_mk' _

theorem proj_surjective : Function.Surjective (proj r K) :=
  QuotientGroup.mk'_surjective _

theorem spScalars_le_stabilizer (W : Submodule K (Fin r ⊕ Fin r → K)) :
    spScalars r K ≤ stabilizer r K W := by
  intro g hg
  rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg
  obtain ⟨c, hc⟩ := hg
  have hmul : ∀ v : Fin r ⊕ Fin r → K,
      ((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) *ᵥ v =
        (c : K) • v := fun v => by
    rw [← hc, Matrix.GeneralLinearGroup.coe_scalar, scalar_apply]
    ext x
    simp [mulVec_diagonal]
  rw [mem_stabilizer]
  refine le_antisymm ?_ fun v hv => ⟨((c⁻¹ : Kˣ) : K) • v, W.smul_mem _ hv, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [mulVecLin_apply, hmul]
    exact W.smul_mem _ hv
  · rw [mulVecLin_apply, hmul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]

theorem spScalars_le_flagStabilizer (I : Set ℕ) : spScalars r K ≤ flagStabilizer r K I :=
  fun _ hg => mem_flagStabilizer.mpr fun _ _ => spScalars_le_stabilizer _ hg

theorem comap_projStabilizer (W : Submodule K (Fin r ⊕ Fin r → K)) :
    (projStabilizer r K W).comap (proj r K) = stabilizer r K W := by
  rw [projStabilizer, Subgroup.comap_map_eq_self]
  rw [ker_proj]
  exact spScalars_le_stabilizer W

theorem flagStabilizer_empty : flagStabilizer r K ∅ = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_flagStabilizer.mpr fun _ h => absurd h (Set.notMem_empty _)

theorem parabolic_data :
    (∀ W : Submodule K (Fin r ⊕ Fin r → K), spScalars r K ≤ stabilizer r K W) ∧
    (∀ I : Set ℕ, spScalars r K ≤ flagStabilizer r K I) ∧
    (∀ W : Submodule K (Fin r ⊕ Fin r → K),
      (projStabilizer r K W).comap (proj r K) = stabilizer r K W) ∧
    (∀ I : Set ℕ,
      ((flagStabilizer r K I).map (proj r K)).comap (proj r K) = flagStabilizer r K I) ∧
    flagStabilizer r K ∅ = ⊤ := by
  refine ⟨spScalars_le_stabilizer, spScalars_le_flagStabilizer, comap_projStabilizer,
    fun I => ?_, flagStabilizer_empty⟩
  rw [Subgroup.comap_map_eq_self]
  rw [ker_proj]
  exact spScalars_le_flagStabilizer I

variable (r K)

abbrev spSylowNormalizers (p : ℕ) : Set (Subgroup (StatedProj (StatedSp r K))) :=
  LinearFlag.sylowNormalizers (StatedProj (StatedSp r K)) p

abbrev spMaximalParabolics (p : ℕ) : Set (Subgroup (StatedProj (StatedSp r K))) :=
  LinearFlag.maximalParabolics (StatedProj (StatedSp r K)) p

abbrev spExtremalParabolics (p : ℕ) : Set (Subgroup (StatedProj (StatedSp r K))) :=
  LinearFlag.extremalParabolics (StatedProj (StatedSp r K)) p

end CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

end

namespace CFSG.RankThree.PartOne.AUTSL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.Assembly.LowTwoRank
open Matrix
open Module
variable {r : ℕ} {K : Type} [Field K]

public theorem spScalars_eq_bot_of_charTwo [NeZero r] [CharP K 2] : spScalars r K = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hg' := hg
  rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg'
  obtain ⟨c, hc⟩ := hg'
  have hmul : ∀ v : Fin r ⊕ Fin r → K,
      ((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) *ᵥ v =
        (c : K) • v := fun v => by
    rw [← hc, Matrix.GeneralLinearGroup.coe_scalar, scalar_apply]
    ext x
    simp [mulVec_diagonal]
  have hform := SymplecticTorusWeyl.mem_statedSp_iff.mp g.2
  have hcc : (c : K) * (c : K) = 1 := by
    have h1 := congrFun (congrFun hform (Sum.inl 0)) (Sum.inr 0)
    have hg2 : ((g : GL (Fin r ⊕ Fin r) K) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) =
        Matrix.scalar (Fin r ⊕ Fin r) (c : K) := by
      rw [← hc, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hg2] at h1
    simpa [Matrix.scalar_apply, Matrix.mul_apply, Matrix.fromBlocks, Matrix.diagonal,
      Matrix.transpose_apply] using h1
  have hc1 : (c : K) = 1 := by
    have h5 : ((c : K) - 1) ^ 2 = 0 := by
      have := sub_pow_char (R := K) (p := 2) (c : K) 1
      rw [this]
      simp [pow_two, hcc]
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h5)
  rw [Subgroup.mem_bot]
  refine Subtype.ext (Units.ext ?_)
  rw [← hc, Matrix.GeneralLinearGroup.coe_scalar, hc1]
  simp

end CFSG.RankThree.PartOne.AUTSL

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.BS4
open Matrix
open Subgroup
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
open SymplecticHigher
open SymplecticFlag
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.ka_easy_scalar_sq {s : StatedSp 2 F} (hs : s ∈ spScalars 2 F) : s * s = 1 := by
  obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf.mp hs :)
  have hsp := SymplecticTorusWeyl.mem_statedSp_iff.mp s.2
  have hc2 : (c : F) * c = 1 := by
    have := congrFun (congrFun hsp (Sum.inl 0)) (Sum.inr 0)
    rw [← hc, Matrix.GeneralLinearGroup.coe_scalar] at this
    simpa [Matrix.scalar_apply] using this
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, ← hc, Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.scalar_apply, hc2]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.BS4

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open Matrix
variable {F : Type} [Field F] [CharP F 2]

public theorem spScalars_eq_bot : spScalars 2 F = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg
  obtain ⟨c, hc⟩ := hg
  have hsp := CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeyl.mem_statedSp_iff.mp g.2
  rw [← hc, GeneralLinearGroup.coe_scalar] at hsp
  have hentry := congrFun (congrFun hsp (Sum.inl 0)) (Sum.inr 0)
  simp [Matrix.scalar_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.diagonal_apply] at hentry
  have hc2 : (c : F) * c = 1 := by simpa using hentry
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : ((c : F) + 1) ^ 2 = 0 := by linear_combination hc2 + ((c : F) + 1) * h2
  have hc1 : (c : F) = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this
    exact this
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [Subgroup.coe_one, ← hc]
  exact Units.ext (by rw [GeneralLinearGroup.coe_scalar, hc1]; simp)

end CFSG.RankThree.PartTwo.KFacts
