module

public import CFSG.ClassicalGroups.Orthogonal.UnitaryOmega.Defs
public import CFSG.RankThree.PartOne.KC.OrthogonalPlanePermutations
import CFSG.ClassicalGroups.Orthogonal.UnitaryOmega.Blocks
import CFSG.ClassicalInvolution.Phan.PhanDn.NormFormType

namespace CFSG.ClassicalGroups.Orthogonal.UnitaryOmega
open CFSG.ClassicalInvolution.PhanDn
open CFSG.ClassicalInvolution.Models.OrthogonalPairs
open CFSG.LieType.BorelTits
open CFSG.Timmesfeld.ClassicalOrders
open CFSG.RankThree.PartOne.KCOrthogonal
open QuadraticMap
variable {F : Type} {K : Type} [Field F] [Field K] [Algebra F K] [Finite K] [CharP K 2] {f : ℕ} (E : QuadExt F K (unitaryInvolution K 2 f))

public theorem normHypForm_coordPlane_anisotropic (n : ℕ) (i : Fin n) :
    ∀ u ∈ coordPlane (LinearEquiv.refl F ((F × F) × (Fin n → K))) i,
      normHypForm E n u = 0 → u = 0 := by
  intro u hu hQu
  obtain ⟨x, rfl⟩ := mem_coordPlane.mp hu
  change normHypForm E n (((0, 0), Pi.single i x) : (F × F) × (Fin n → K)) = 0 at hQu
  have hsum : (∑ j : Fin n, normQuad E ((Pi.single i x : Fin n → K) j)) = normQuad E x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hQx : normQuad E x = 0 := by
    rw [normHypForm_apply_coord] at hQu
    simpa [hypPlane_apply, hsum] using hQu
  have hx : x = 0 := (normQuad_eq_zero_iff E).1 hQx
  subst hx
  simp

end CFSG.ClassicalGroups.Orthogonal.UnitaryOmega
