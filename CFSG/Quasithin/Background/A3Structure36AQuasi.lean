module

import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Centralizer
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.GroupTheory.Fitting.LayerTopBot
public import CFSG.Quasithin.Background.A3ComponentsQuotient

public section

namespace CFSG.Quasithin

namespace A36A

variable {X : Type*} [Group X]

theorem center_le_fittingSubgroup : Subgroup.center X ≤ CFSG.fittingSubgroup X :=
  le_sSup (show Subgroup.center X ∈ {N : Subgroup X | N.Normal ∧ Group.IsNilpotent N} from
    ⟨inferInstance, inferInstance⟩)

theorem center_le_solvableRadical : Subgroup.center X ≤ CFSG.solvableRadical X :=
  Timmesfeld.Bridge.le_solvableRadical' inferInstance inferInstance

theorem solvableRadical_le_center [Finite X]
    (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X) :
    CFSG.solvableRadical X ≤ Subgroup.center X := by
  set R : Subgroup X := CFSG.solvableRadical X
  have hRn : R.Normal := inferInstance
  have hRs : Group.IsSolvable ↥R := A3.solvableRadical_isSolvable
  have hFR : CFSG.fittingSubgroupOf R ≤ Subgroup.center X :=
    (CFSG.fittingSubgroupOf_le_fittingSubgroup R hRn).trans hF
  intro r hr
  have hcent : (⟨r, hr⟩ : ↥R) ∈ Subgroup.centralizer (CFSG.fittingSubgroup ↥R : Set ↥R) := by
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    have hfZ : (f : X) ∈ Subgroup.center X := hFR (Subgroup.mem_map_of_mem R.subtype hf)
    exact Subtype.ext (Subgroup.mem_center_iff.mp hfZ r).symm
  have hrF := CFSG.centralizer_fittingSubgroup_le_fittingSubgroup_of_solvable hRs hcent
  exact hFR (Subgroup.mem_map_of_mem R.subtype hrF)

theorem center_eq_solvableRadical [Finite X]
    (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X) :
    Subgroup.center X = CFSG.solvableRadical X :=
  le_antisymm center_le_solvableRadical (solvableRadical_le_center hF)

theorem fittingSubgroup_eq_center (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X) :
    CFSG.fittingSubgroup X = Subgroup.center X :=
  le_antisymm hF center_le_fittingSubgroup

theorem isQuasisimple_of_fitting_le_center [Finite X] (hperf : Group.IsPerfect X)
    (hs : IsSimpleGroup (X ⧸ CFSG.solvableRadical X))
    (hna : ∃ a b : X ⧸ CFSG.solvableRadical X, a * b ≠ b * a)
    (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X) :
    CFSG.IsQuasisimple X := by
  let e : X ⧸ CFSG.solvableRadical X ≃* X ⧸ Subgroup.center X :=
    QuotientGroup.quotientMulEquivOfEq (center_eq_solvableRadical hF).symm
  have := hs
  obtain ⟨a, b, hab⟩ := hna
  exact ⟨hperf, e.symm.isSimpleGroup, e a, e b, fun h => hab (e.injective (by
    rw [map_mul, map_mul, h]))⟩

theorem oddCore_eq_center [Finite X] (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X)
    (hodd : Odd (Nat.card (Subgroup.center X))) :
    CFSG.oddCore X = Subgroup.center X := by
  refine le_antisymm ?_ (le_sSup ⟨inferInstance, hodd⟩)
  refine sSup_le fun N hN => ?_
  obtain ⟨hNn, hNodd⟩ := hN
  have hs : Group.IsSolvable ↥N := CFSG.FeitThompson.isSolvable_of_odd_natCard ↥N hNodd
  exact ((Timmesfeld.Bridge.le_solvableRadical' hNn hs).trans (center_eq_solvableRadical hF).ge)

theorem generalizedFitting_ne_fittingSubgroup (hQ : CFSG.IsQuasisimple X)
    (hF : CFSG.fittingSubgroup X ≤ Subgroup.center X) :
    CFSG.generalizedFitting X ≠ CFSG.fittingSubgroup X := by
  intro h
  rw [WholeGroup.generalizedFitting_eq_top_of_isQuasisimple hQ] at h
  rw [← h] at hF
  have hc : Subgroup.center X = ⊤ := top_le_iff.mp hF
  obtain ⟨-, -, a, b, hab⟩ := hQ
  have : Subsingleton (X ⧸ Subgroup.center X) := QuotientGroup.subsingleton_iff.mpr hc
  exact hab (Subsingleton.elim _ _)

end A36A

end CFSG.Quasithin

end

namespace CFSG.QuasithinUnique.Vol2Native

public theorem fittingSubgroup_le_pCore_sup_oddCore (X : Type) [Group X] [Finite X] :
    CFSG.fittingSubgroup X ≤ CFSG.pCore 2 X ⊔ CFSG.oddCore X :=
  CFSG.WholeGroup.fittingSubgroup_le_pCore_two_sup_oddCore

end CFSG.QuasithinUnique.Vol2Native
