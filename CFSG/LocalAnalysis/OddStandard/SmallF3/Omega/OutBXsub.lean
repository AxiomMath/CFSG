module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Outside
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem aor_perfect_le_twoRes [Finite G] {K H : Subgroup G} (hKH : K ≤ H)
    (hK : Group.IsPerfect K) : K ≤ twoRes H := by
  calc K ≤ Subgroup.closure {y : G | y ∈ K ∧ Odd (orderOf y)} :=
        perfect_le_closure_odd K hK
    _ ≤ Subgroup.closure {y : G | y ∈ H ∧ Odd (orderOf y)} :=
        Subgroup.closure_mono fun y hy => ⟨hKH hy.1, hy.2⟩
    _ = twoRes H := rfl

theorem aor_inSubgroup_layer_le_twoRes [Finite G] (K : Subgroup G) :
    CFSG.inSubgroup CFSG.layer K ≤ twoRes K := by
  unfold CFSG.inSubgroup
  rw [CFSG.layer.eq_sSup]
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun J hJ => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact aor_perfect_le_twoRes (Subgroup.map_subtype_le J) (hJ.1.1.map K.subtype)

theorem asc82XSub_le_twoRes [Finite G] (L : Subgroup G) (s : G) (ε : ℤˣ) (X : Subgroup G)
    (hX : Asc82XSub L s ε X) : X ≤ twoRes (centralizer ({s} : Set G)) := by
  have hmono : twoRes (L ⊓ centralizer ({s} : Set G)) ≤ twoRes (centralizer ({s} : Set G)) :=
    twoRes_mono inf_le_right
  rcases hX with rfl | ⟨-, rfl⟩
  · exact (aor_inSubgroup_layer_le_twoRes (L ⊓ centralizer ({s} : Set G))).trans hmono
  · exact (Subgroup.map_subtype_le _).trans hmono

end CFSG.OddStandard.SmallF3.Omega
