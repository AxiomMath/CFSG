module

public import CFSG.ClassicalInvolution.Models.SymplecticPairs.ShortRoot
public import CFSG.ClassicalInvolution.WeakCT.Defs
import CFSG.ClassicalInvolution.Models.SymplecticPairs.TypeCRecognition
import CFSG.Mathlib.Topology.EMetricSpace.PairReduction
import CFSG.RankThree.PartOne.CTP.SpEven

namespace CFSG.ClassicalInvolution.WeakCT
open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution.Models.SymplecticPairs (longBlock shortBlock)
open scoped MatrixGroups

public theorem spCharts_recog {n f : ℕ} (hadm : StatedLieAdmissible .PSp n 2 f) (hn : 3 ≤ n)
    {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = 2 ^ f)
    (hq : 4 ≤ Nat.card F) {G : Type} [Group G] (U : Fin n → Subgroup G)
    (hcomm : ∀ i j : Fin n, i.val + 1 < j.val → ∀ a ∈ U i, ∀ b ∈ U j, a * b = b * a)
    (hpair : ∀ i j : Fin n, i.val + 1 = j.val → j.val + 1 < n →
      ∃ W, LinearBlockStandardPair F W (U i) (U j))
    (hsp : ∀ i j : Fin n, i.val + 1 = n → j.val + 2 = n →
      ∃ W, CFSG.ClassicalInvolution.Models.SymplecticPairs.SymplecticBlockStandardPair F W
        (U i) (U j)) :
    ∃ Ψ : StatedSp n F →* G, Ψ.ker ≤ Subgroup.center (StatedSp n F) ∧
      Ψ.range = ⨆ k, U k := by
  let Ks : Subgroup G := ⨆ k, U k
  have hUle : ∀ k, U k ≤ Ks := fun k => le_iSup U k
  obtain ⟨Ψ', hsurj, hker, -⟩ :=
    CFSG.RankThree.PartOne.CTP.weakCT_symplectic_even hadm hn hF hq
      (fun k => (U k).subgroupOf Ks)
      (iSup_subgroupOf_self U)
      (fun i j hij a ha b hb =>
        Subtype.ext (hcomm i j hij a.1 (Subgroup.mem_subgroupOf.mp ha) b.1
          (Subgroup.mem_subgroupOf.mp hb)))
      (fun i j hij hj => by
        obtain ⟨W, hW⟩ := hpair i j hij hj
        exact ⟨W.subgroupOf Ks,
          CFSG.ClassicalInvolution.Models.SymplecticPairs.linearBlockStandardPair_subgroupOf
            ((CFSG.ClassicalInvolution.Models.SymplecticPairs.linearBlockStandardPair_le_sup
              hW).trans (sup_le (hUle i) (hUle j))) hW⟩)
      (fun i j hi hj => by
        obtain ⟨W, hW⟩ := hsp i j hi hj
        exact ⟨W.subgroupOf Ks,
          CFSG.ClassicalInvolution.Models.SymplecticPairs.symplecticBlockStandardPair_subgroupOf
            ((CFSG.ClassicalInvolution.Models.SymplecticPairs.symplecticBlockStandardPair_le_sup
              hW).trans (sup_le (hUle i) (hUle j))) hW⟩)
  refine ⟨Ks.subtype.comp Ψ', ?_, ?_⟩
  · intro x hx
    exact hker (Subtype.ext (MonoidHom.mem_ker.mp hx))
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hsurj, Subgroup.map_top,
      Subgroup.range_subtype]

end CFSG.ClassicalInvolution.WeakCT
