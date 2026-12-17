module

public import CFSG.GH74.GLS.Stage2.Local.P34Stmt
import CFSG.GH74.GLS.Stage2.Local.P34Bar
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.GH74.GLS.Stage2.Local.P34
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

public theorem perfect_hbar_le {H : Subgroup G} (hPerf : PerfInJ H) {Q : Subgroup (HBar H)} (hQ : ⁅Q, Q⁆ = Q) :
    Q ≤ generalizedFitting (HBar H) := by
  obtain ⟨P, hP, hmap⟩ := perfect_lift (mkH H) (QuotientGroup.mk'_surjective _) hQ
  have hP' : ⁅P.map H.subtype, P.map H.subtype⁆ = P.map H.subtype := by
    rw [← Subgroup.map_commutator, hP]
  have hle : P.map H.subtype ≤ H := Subgroup.map_subtype_le P
  have h1 := hPerf (P.map H.subtype) hle (Subgroup.isPerfect_iff.2 hP')
  have hbar : barIn H (P.map H.subtype) = Q := by
    have hsub : (P.map H.subtype).subgroupOf H = P :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective P
    unfold barIn
    rw [hsub]
    exact hmap
  rwa [hbar] at h1

end CFSG.GH74.GLS.Stage2.Local.P34
