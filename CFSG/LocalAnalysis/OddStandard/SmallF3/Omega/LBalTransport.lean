module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Defs
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitTwoComp
import CFSG.LocalAnalysis.ComponentInitial.SolvableCoreComponents
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCorrSourceChange
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.FeitThompson.OddOrderTheorem_8

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.ComponentClassification.HarrisLit

variable {G : Type} [Group G]

theorem isTwoComponentIn_subgroupOf_of_isComponentIn [Finite G] (y : G)
    (s : ↥(centralizer ({y} : Set G))) {J : Subgroup G}
    (hJ : IsComponentIn J (centralizer ({(s : G), y} : Set G))) :
    IsTwoComponentIn (J.subgroupOf (centralizer ({y} : Set G)))
      (centralizer ({s} : Set ↥(centralizer ({y} : Set G)))) := by
  have hle : centralizer ({(s : G), y} : Set G) ≤ centralizer ({y} : Set G) :=
    centralizer_pair_le _ _
  have hJle : J.subgroupOf (centralizer ({y} : Set G)) ≤
      centralizer ({s} : Set ↥(centralizer ({y} : Set G))) := by
    rw [← centralizer_pair_subgroupOf y s]
    exact fun g hg => hJ.1 hg
  rw [isTwoComponentIn_iff hJle, ← centralizer_pair_subgroupOf y s,
    ComponentClassification.UnbalancedCorr.isPComponent_subgroupOf_subgroupOf_iff' hle 2
      Nat.prime_two]
  exact GH74.GLS.Stage2.Signalizer.Odd87.subsec_isPComponent_two hJ.2

theorem isComponentIn_map_subtype_of_isTwoComponent [Finite G] (hA1 : AschA1 G) {y : G}
    (hy : orderOf y = 2) {K' : Subgroup ↥(centralizer ({y} : Set G))} (hK' : IsTwoComponent K') :
    IsComponentIn (K'.map (centralizer ({y} : Set G)).subtype) (centralizer ({y} : Set G)) := by
  have h1 : IsComponent K' := hA1 y hy K' ((isTwoComponent_iff_isPComponent K').1 hK')
  refine ⟨Subgroup.map_subtype_le K', ?_⟩
  have h2 : (K'.map (centralizer ({y} : Set G)).subtype).subgroupOf (centralizer ({y} : Set G)) =
      K' := Subgroup.comap_map_eq_self_of_injective (centralizer _).subtype_injective K'
  rw [h2]
  exact h1

theorem map_subtype_conj_eq_conjugate {y u : G} (hu : orderOf u = 2)
    (s : ↥(centralizer ({y} : Set G))) (hs : (s : G) = u)
    (K : Subgroup ↥(centralizer ({y} : Set G))) :
    (K.map (MulAut.conj s).toMonoidHom).map (centralizer ({y} : Set G)).subtype =
      CFSG.conjugate (K.map (centralizer ({y} : Set G)).subtype) u := by
  have hu2 : u * u = 1 := by
    have h := pow_orderOf_eq_one u
    rwa [hu, pow_two] at h
  have hinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu2
  unfold CFSG.conjugate
  rw [hinv, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext g
  simp [MulAut.conj_apply, hs]

end CFSG.OddStandard.SmallF3.Omega
