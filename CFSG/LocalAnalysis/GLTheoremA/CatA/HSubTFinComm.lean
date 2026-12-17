module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Blueprint.SourceClassicalTransportLinear
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT

open CFSG.Open
open scoped commutatorElement

theorem commutator_subgroupOf_normal {G : Type} [Group G] {H M : Subgroup G} (hHM : H ≤ M)
    (hn : (H.subgroupOf M).Normal) : (⁅H, H⁆.subgroupOf M).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  set f : G →* G := (MulAut.conj (g : G)).toMonoidHom with hf
  have hmapH : H.map f ≤ H := by
    rintro _ ⟨y, hy, rfl⟩
    exact Subgroup.mem_subgroupOf.mp (hn.conj_mem ⟨y, hHM hy⟩ (Subgroup.mem_subgroupOf.mpr hy) g)
  have hmap : ⁅H, H⁆.map f ≤ ⁅H, H⁆ := by
    rw [hf, Subgroup.map_commutator]
    exact Subgroup.commutator_mono hmapH hmapH
  exact hmap (Subgroup.mem_map_of_mem f hx)

theorem isSubnormal_commutator_open {G : Type} [Group G] {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal ⁅H, H⁆ K := by
  induction h with
  | refl H =>
    refine IsSubnormal.step (sd_commutator_self_le H) ?_ (IsSubnormal.refl H)
    exact commutator_subgroupOf_normal le_rfl
      ⟨fun n hn g => Subgroup.mem_subgroupOf.mpr (H.mul_mem (H.mul_mem g.2
        (Subgroup.mem_subgroupOf.mp hn)) (H.inv_mem g.2))⟩
  | step hHM hn hMK _ =>
    exact IsSubnormal.step ((sd_commutator_self_le _).trans hHM)
      (commutator_subgroupOf_normal hHM hn) hMK

end CFSG.LocalAnalysis.GLTheoremA.HSubT

end
