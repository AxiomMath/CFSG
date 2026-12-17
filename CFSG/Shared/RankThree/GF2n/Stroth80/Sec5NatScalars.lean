module

public import CFSG.RankThree.GF2n.Stroth80.Sec5NatScalars
import CFSG.Mathlib.Order.Hom.PowersetCard

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.RankThree.GF2n.Stroth80
open scoped Matrix

public theorem s15k_abs_comm_id {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]
    (hF : Nat.card F = 2) (i0 : ι) {X : Subgroup (GL ι F)} (hX : AddCommutantScalar X)
    (g : (ι → F) ≃+ (ι → F))
    (hg : ∀ γ ∈ X, ∀ v : ι → F,
      g ((γ : Matrix ι ι F) *ᵥ v) = (γ : Matrix ι ι F) *ᵥ g v) (v : ι → F) : g v = v := by
  obtain ⟨c, hc⟩ := hX g.toAddMonoidHom hg
  rcases eq_zero_or_eq_one_of_card hF c with rfl | rfl
  · exfalso
    have h0 : g (Pi.single i0 1) = g 0 := by
      rw [map_zero]
      exact (hc _).trans (zero_smul _ _)
    have h1 := congrFun (g.injective h0) i0
    simp at h1
  · exact (hc v).trans (one_smul _ _)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
