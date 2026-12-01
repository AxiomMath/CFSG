module

public import CFSG.Sporadic.Schreier.LyGeneration
public import CFSG.Sporadic.SchreierLemmas.LocalRestrictionSchreier

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.SchreierLemmas CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms
open Certificates.certificate3085 (lySeed)

theorem center_map_lySylow :
    (Subgroup.center (lySylow : Subgroup (J lySeed))).map
        (lySylow : Subgroup (J lySeed)).subtype =
      Subgroup.zpowers (lyz lySeed) := by
  change (Subgroup.center (lyS lySeed)).map (lyS lySeed).subtype = _
  rw [center_lyS, MonoidHom.map_zpowers]
  rfl

theorem lyC_eq_centralizer_center :
    lyC lySeed = Subgroup.centralizer
    (((Subgroup.center (lySylow : Subgroup (J lySeed))).map
      (lySylow : Subgroup (J lySeed)).subtype : Subgroup (J lySeed)) :
      Set (J lySeed)) := by
  rw [center_map_lySylow, full_involution_centralizer.1]
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    have hz : lyz lySeed ∈ Subgroup.centralizer ({x} : Set (J lySeed)) := by
      rw [Subgroup.mem_centralizer_singleton_iff]; exact h.symm
    have := (Subgroup.zpowers_le.2 hz) hy
    rw [Subgroup.mem_centralizer_singleton_iff] at this
    exact this
  · intro h
    exact (h (lyz lySeed) (Subgroup.mem_zpowers (lyz lySeed))).symm

theorem finite_mulAut_lyC : Finite (MulAut (lyC lySeed)) :=
  Finite.of_injective (fun f : MulAut (lyC lySeed) => (f : lyC lySeed → lyC lySeed))
    DFunLike.coe_injective

theorem matrix_schreier :
    Group.IsSolvable (Outer (J lySeed)) := by
  have hCsolv : Group.IsSolvable
      (pointwiseFixingAut ((lySylow : Subgroup (J lySeed)).subgroupOf (lyC lySeed))) := by
    change Group.IsSolvable (pointwiseFixingAut ((lyS lySeed).subgroupOf (lyC lySeed)))
    have := finite_mulAut_lyC
    have := isPGroup_fixes_S.isNilpotent
    infer_instance
  exact local_restriction_Schreier_criterion (G := J lySeed) lySylow (lyQ lySeed)
    (by exact lyQ_le) (lyC lySeed)
    (by exact lyC_eq_centralizer_center) (lyN lySeed) rfl (by exact intrinsic_local_generation.2.2)
    (by exact isSolvable_mulAut_lyS) (by exact hCsolv) (by exact local_automorphism_bounds.2.2)

end CFSG.Sporadic.LySchreier
