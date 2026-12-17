module

public import CFSG.LocalAnalysis.StandardType.GGK1CCoDefs
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SympInnerExport
public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.GroupTheory.LocalCores.Layer.CentralExtension
public import CFSG.Assembly.Subnormal
import CFSG.Mathlib.Topology.EMetricSpace.PairReduction
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LayerCentralFix_5

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open Polynomial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag (proj)
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
  (spScalars ker_proj proj_surjective spScalars_le_center)
open CFSG.HardMathSupport.Solomon.Coordinator
  (fixSubgroup mem_fixSubgroup map_fixSubgroup_le normal_map_fixSubgroup)
open CFSG.RankThree.Classical (spEnd IsReciprocalTransversal)
open CFSG.RankThree.PartOne.KCPrimary

theorem ggK1CCo_component_eq {p nf d r : ℕ} {K : Type} [Field K] [Finite K]
    {x : ↥(StatedSp r K)} {m : List ℕ} (F : ggK1CCo_Family p nf d r K x m)
    {J : Subgroup (StatedProj (StatedSp r K))}
    (hJ : CFSG.Assembly.IsComponentOf J (ggFixSub (MulAut.conj (proj r K x)))) :
    ∃ i : F.ι, CFSG.IsQuasisimple ↥⁅F.A i, F.A i⁆ ∧
      J = (⁅F.A i, F.A i⁆).map (proj r K) := by
  classical
  have : Finite F.ι := F.fin
  have : Finite (StatedProj (StatedSp r K)) := inferInstance
  have hJ' : CFSG.Open.IsComponentOf J (fixSubgroup (MulAut.conj (proj r K x))) := by
    rw [ggK1Abu_fixSub_eq_fixSubgroup] at hJ
    exact (CFSG.Assembly.isComponentOf_iff_open).mp hJ
  have hker : (proj r K).ker ≤ Subgroup.center (StatedSp r K) := by
    rw [ker_proj]
    exact spScalars_le_center
  have hmain :=
    CFSG.HardMathSupport.Solomon.Coordinator.LieComp.components_conj_of_orbit_family
      (X := StatedSp r K) (T := StatedProj (StatedSp r K)) (proj r K)
      (proj_surjective (r := r) (K := K)) hker x F.A F.hcomm F.hjoin F.htame
  obtain ⟨i, hq, hJeq⟩ := hmain J hJ'
  exact ⟨i, hq, hJeq⟩

theorem ggK1CCo_factor_component {p nf d r : ℕ} {K : Type} [Field K] [Finite K]
    {x : ↥(StatedSp r K)} {m : List ℕ} (F : ggK1CCo_Family p nf d r K x m)
    (i : F.ι) (hq : CFSG.IsQuasisimple ↥⁅F.A i, F.A i⁆) :
    CFSG.Assembly.IsComponentOf ((⁅F.A i, F.A i⁆).map (proj r K))
      (ggFixSub (MulAut.conj (proj r K x))) := by
  classical
  have hαβ : ∀ k : StatedSp r K,
      proj r K (MulAut.conj x k) = MulAut.conj (proj r K x) (proj r K k) := by
    intro k
    simp only [MulAut.conj_apply, map_mul, map_inv]
  have hker : (proj r K).ker ≤ Subgroup.center (StatedSp r K) := by
    rw [ker_proj]
    exact spScalars_le_center
  have hsub1 : CFSG.Assembly.IsSubnormal ⁅F.A i, F.A i⁆ (F.A i) :=
    CFSG.Assembly.IsSubnormal.step (Subgroup.commutator_le_self (F.A i))
      (normal_commutator_subgroupOf (F.A i)) (CFSG.Assembly.IsSubnormal.refl _)
  have hsub2 : CFSG.Assembly.IsSubnormal (F.A i) (⨆ j : F.ι, F.A j) :=
    CFSG.Assembly.IsSubnormal.step (le_iSup F.A i)
      (ggK1Dc_iSup_normal F.A F.hcomm i) (CFSG.Assembly.IsSubnormal.refl _)
  have hsubX : CFSG.Assembly.IsSubnormal ⁅F.A i, F.A i⁆ (⨆ j : F.ι, F.A j) :=
    hsub1.trans hsub2
  have hsubXmap : CFSG.Assembly.IsSubnormal ((⁅F.A i, F.A i⁆).map (proj r K))
      ((⨆ j : F.ι, F.A j).map (proj r K)) :=
    hsubX.map (proj r K)
  have hC_le : (⨆ j : F.ι, F.A j).map (proj r K) ≤
      ggFixSub (MulAut.conj (proj r K x)) := by
    rw [F.hjoin, ← HardMathSupport.Solomon.Coordinator.b3Lie_fixSubgroup_conj x,
      ggK1Abu_fixSub_eq_fixSubgroup (MulAut.conj (proj r K x))]
    exact map_fixSubgroup_le (proj r K) hker (MulAut.conj x)
      (MulAut.conj (proj r K x)) hαβ
  have hC_norm : (((⨆ j : F.ι, F.A j).map (proj r K)).subgroupOf
      (ggFixSub (MulAut.conj (proj r K x)))).Normal := by
    rw [F.hjoin, ← HardMathSupport.Solomon.Coordinator.b3Lie_fixSubgroup_conj x,
      ggK1Abu_fixSub_eq_fixSubgroup (MulAut.conj (proj r K x))]
    exact normal_map_fixSubgroup (proj r K) hker (MulAut.conj x)
      (MulAut.conj (proj r K x)) hαβ (proj_surjective (r := r) (K := K))
  have hsubTop : CFSG.Assembly.IsSubnormal ((⨆ j : F.ι, F.A j).map (proj r K))
      (ggFixSub (MulAut.conj (proj r K x))) :=
    CFSG.Assembly.IsSubnormal.step hC_le hC_norm (CFSG.Assembly.IsSubnormal.refl _)
  have hsub : CFSG.Assembly.IsSubnormal ((⁅F.A i, F.A i⁆).map (proj r K))
      (ggFixSub (MulAut.conj (proj r K x))) :=
    hsubXmap.trans hsubTop
  have hnotker : ¬ ⁅F.A i, F.A i⁆ ≤ (proj r K).ker :=
    HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433.not_le_ker_of_isQuasisimple_aux (proj r K) hker hq
  have hqs_img : CFSG.IsQuasisimple ↥((⁅F.A i, F.A i⁆).map (proj r K)) :=
    CFSG.LocalCores.isQuasisimple_map hq (proj r K) hnotker
  exact ⟨hsub.le, hsub, ⟨hqs_img.1.commutator_eq_top, hqs_img.2.1⟩⟩

end CFSG.StandardType

end
