module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Defs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5B513Norm
public import CFSG.GroupTheory.Fitting.LayerTopBot

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {G : Type} [Group G]

private def sec5b517_restrictIso (φ : G ≃* G) (X X' : Subgroup G)
    (h : X.map φ.toMonoidHom = X') : X ≃* X' :=
  (MulEquiv.subgroupMap φ X).trans (MulEquiv.subgroupCongr h)

private theorem sec5b517_inSubgroup_layer_map (φ : G ≃* G) (X X' : Subgroup G)
    (h : X.map φ.toMonoidHom = X') :
    CFSG.inSubgroup CFSG.layer X' = (CFSG.inSubgroup CFSG.layer X).map φ.toMonoidHom := by
  have key := Semidihedral.PerfectLayerNormalization.isomorphism_maps_actual_layer (sec5b517_restrictIso φ X X' h)
  unfold CFSG.inSubgroup
  rw [← key, Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem sec5b517_inSubgroup_layer_conjugate (X : Subgroup G) (g : G) :
    CFSG.inSubgroup CFSG.layer (CFSG.conjugate X g) =
      CFSG.conjugate (CFSG.inSubgroup CFSG.layer X) g := by
  exact sec5b517_inSubgroup_layer_map (MulAut.conj g⁻¹) X (CFSG.conjugate X g) rfl

theorem sec5b517_layerC5_conj (d g : G) :
    layerC5 (g⁻¹ * d * g) = CFSG.conjugate (layerC5 d) g := by
  unfold layerC5
  rw [sec5b517_centralizer_conj d g]
  exact sec5b517_inSubgroup_layer_conjugate (centralizer ({d} : Set G)) g

theorem sec5b517_twoRes_cov {z g : G} (hg : g ∈ centralizer ({z} : Set G)) (d : G) :
    twoRes (centralizer ({z} : Set G) ⊓ layerC5 (g⁻¹ * d * g)) =
      CFSG.conjugate (twoRes (centralizer ({z} : Set G) ⊓ layerC5 d)) g := by
  have hz : CFSG.conjugate (centralizer ({z} : Set G)) g = centralizer ({z} : Set G) :=
    (sec63P_conjugate_eq_iff (L := centralizer ({z} : Set G)) (g := g)).mpr
      (Subgroup.le_normalizer hg)
  have harg : centralizer ({z} : Set G) ⊓ CFSG.conjugate (layerC5 d) g =
      CFSG.conjugate (centralizer ({z} : Set G) ⊓ layerC5 d) g := by
    rw [sec5b517_conjugate_inf, hz]
  rw [sec5b517_layerC5_conj]
  rw [harg]
  exact sec5b513_twoRes_conjugate (centralizer ({z} : Set G) ⊓ layerC5 d) g

end CFSG.OddStandard.SmallF3.Omega
