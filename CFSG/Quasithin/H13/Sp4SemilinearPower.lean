module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherAutomorphismData
public import CFSG.Quasithin.H13.NQTermCommonSylow

public section

namespace CFSG.Quasithin.H13.Sp4

open Subgroup CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
  CFSG.Quasithin.H13.NQTerm CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher (conjAut fieldAut fieldSp conjSp
  spSemilinearAutGroup statedSp_le_gsp conjAut_proj fieldAut_proj coe_fieldSp coe_conjSp)
open scoped Pointwise

variable {k : Type} [Field k]

theorem conjAut_apply_eq (g : StatedSp 2 k) (x : StatedProj (StatedSp 2 k)) :
    conjAut 2 k ⟨g, statedSp_le_gsp g.2⟩ x = proj 2 k g * x * (proj 2 k g)⁻¹ := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  change conjAut 2 k ⟨g, statedSp_le_gsp g.2⟩ (proj 2 k y) = _
  rw [conjAut_proj]
  have h : conjSp 2 k ⟨g, statedSp_le_gsp g.2⟩ y = g * y * g⁻¹ := Subtype.ext (by
    rw [coe_conjSp]
    rfl)
  rw [h, map_mul, map_mul, map_inv]
  rfl

end CFSG.Quasithin.H13.Sp4
