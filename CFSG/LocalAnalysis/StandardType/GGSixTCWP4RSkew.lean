module

public import CFSG.LocalAnalysis.StandardType.GGSixTCWP4RC1

public section

namespace CFSG.StandardType.TableCRes

open Certificates.TcRes CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.LieType.Chevalley CFSG.HardMathSupport.Timmesfeld.LangTorus

section Skew

variable {τ : Tag} {S : TcrSys}

theorem tch_map_decomp (φ : AddMonoid.End (Fin τ.rank → ℤ)) (γ : Fin τ.rank → ℤ) :
    φ γ = ∑ j : Fin τ.rank, γ j • φ (Pi.single j 1) := by
  conv_lhs => rw [HardMathSupport.Timmesfeld.Tables.T1b.eq_sum_single γ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]

private theorem tc_iform_skew
    (φ : AddMonoid.End (Fin τ.rank → ℤ)) (hφ : ∀ x y, iform (φ x) (φ y) = iform x y)
    (hφ2 : ∀ x, φ (φ x) = -x) (x y : Fin τ.rank → ℤ) : iform (φ x) y = - iform x (φ y) := by
  have h := hφ (φ x) y
  rw [hφ2 x] at h
  rw [← h]
  exact HardMathSupport.Timmesfeld.CrossChar.iform_neg_fst x (φ y)

theorem tch_skew_self
    (φ : AddMonoid.End (Fin τ.rank → ℤ)) (hφ : ∀ x y, iform (φ x) (φ y) = iform x y)
    (hφ2 : ∀ x, φ (φ x) = -x) (x : Fin τ.rank → ℤ) : iform (φ x) x = 0 := by
  have h := tc_iform_skew φ hφ hφ2 x x
  rw [iform_comm x (φ x)] at h
  linarith

end Skew

end CFSG.StandardType.TableCRes

end
