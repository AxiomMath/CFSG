module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs14
import CFSG.GroupTheory.CoprimeSupPCore

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open CFSG.LocalAnalysis.RankThreeUC
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem oddN_hyp919c_of_commutator_le (D : Data G) {L D₃ Z : Subgroup G} {r : ℕ}
    (hL : L ∈ calC D.M) (hD₃L : D₃ ≤ L) (hD₃ : Nat.card D₃ = 3)
    (hD₃U : D₃ ∈ uniqueSet D.M) (hr : r.Prime) (hr2 : r ≠ 2) (hZr : IsPGroup r Z)
    (hZ1 : Z ≠ ⊥) (hZL : ⁅Z, L⁆ ≤ pCoreOf 2 L)
    (hHM : ¬ normalizer (Z : Set G) ≤ D.M) :
    PartTwo.Hyp919c D L D₃ (L ⊓ centralizer (Z : Set G)) (normalizer (Z : Set G)) := by
  have hYL : L ⊓ centralizer (Z : Set G) ≤ L := inf_le_left
  have hYM : L ⊓ centralizer (Z : Set G) ≤ D.M := hYL.trans hL.1.le
  have hYH : L ⊓ centralizer (Z : Set G) ≤ normalizer (Z : Set G) :=
    (inf_le_right : L ⊓ centralizer (Z : Set G) ≤ centralizer (Z : Set G)).trans
      (Subgroup.centralizer_le_normalizer _)
  have hsup : L = (L ⊓ centralizer (Z : Set G)) ⊔ pCoreOf 2 L :=
    (GroupTheory.inf_centralizer_sup_pCoreOf_eq_aux hr hr2 hZr hZL).symm
  have hsup' : L = (L ⊓ (L ⊓ centralizer (Z : Set G))) ⊔ pCoreOf 2 L := by
    rw [inf_eq_right.mpr hYL]
    exact hsup
  have hN : ((L ⊓ (L ⊓ centralizer (Z : Set G))).subgroupOf
      (L ⊓ centralizer (Z : Set G))).Normal := by
    rw [inf_eq_right.mpr hYL, Subgroup.subgroupOf_self]
    exact inferInstance
  have hidx : ((L ⊓ (L ⊓ centralizer (Z : Set G))).subgroupOf
      (L ⊓ centralizer (Z : Set G))).index = 2 ^ 0 := by
    rw [inf_eq_right.mpr hYL, Subgroup.subgroupOf_self, Subgroup.index_top, pow_zero]
  exact ⟨hL, hD₃L, hD₃, hD₃U, hYM, hsup', hN, ⟨0, hidx⟩,
    oddN_normalizer_ne_top_of_isPGroup D hr hZr hZ1, hYH, hHM⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22
