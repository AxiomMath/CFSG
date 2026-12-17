module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg.FamDefs
import CFSG.HardMathSupport.Solomon.UniquenessMaximal.GenL3.SylowIndex
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg

public theorem k330c_torusBig_of_abelian {G : Type} [Group G] [Finite G] {L : ℕ}
    {H : Subgroup G} (hcomm : IsMulCommutative H) (hidx : ¬ 3 ∣ H.index)
    (hcard : L ≤ Nat.card H) : TorusBig G L := by
  intro Z hZ hZ9
  obtain ⟨x, hx⟩ :=
    CFSG.HardMathSupport.Solomon.UniquenessMaximal.GenL3.exists_conj_le_of_not_dvd_index
      Nat.prime_three H hidx Z hZ.isPGroup
  let H' : Subgroup G := H.map (MulAut.conj x⁻¹).toMonoidHom
  have hZH' : Z ≤ H' := by
    intro z hz
    refine Subgroup.mem_map.2 ⟨x * z * x⁻¹, hx z hz, ?_⟩
    show (MulAut.conj x⁻¹) (x * z * x⁻¹) = z
    rw [MulAut.conj_apply]
    group
  have hH'comm : IsMulCommutative H' := pca_comm_map _ hcomm
  have hH'cen : H' ≤ Subgroup.centralizer (Z : Set G) := by
    rw [Subgroup.le_centralizer_iff]
    exact hZH'.trans (Subgroup.le_centralizer_iff_isMulCommutative.2 hH'comm)
  have hH'norm : H' ≤ Subgroup.normalizer (Z : Set G) :=
    hH'cen.trans (Subgroup.centralizer_le_normalizer _)
  calc L ≤ Nat.card H := hcard
    _ = Nat.card H' := (Subgroup.card_map_of_injective (MulAut.conj x⁻¹).injective).symm
    _ ≤ Nat.card (Subgroup.normalizer (Z : Set G)) := Subgroup.card_le_of_le hH'norm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg
