module

public import CFSG.Monster.Existence.TwoPoint.ShapeSixCover
import CFSG.Shared.Monster.Existence.Census.TwoClasses

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.Existence

open CFSG.Monster CFSG.Monster.Code CFSG.Monster.Spin CFSG.Monster.SpinLattice
  CFSG.Monster.Griess CFSG.Monster.Visible CFSG.Monster.Generated CFSG.Monster.B.Short
  CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Sp8

theorem shapeSix_isConj_tGriess_uGriess :
    IsConj tGriess uGriess :=
  isConj_tGriess_of_trace orderOf_uGriess
    (trace_of_mem_FE right_mem_kleinSubgroup uGriess_ne_one)

@[expose] noncomputable def uGriessCent : cent tGriess := ⟨uGriess, shapeSix_uGriess_mem_cent⟩

theorem centToShat_uGriessCent
    (hG : Gmat = AutO) :
    ((centToShat hG uGriessCent : Shat) : Dfull) = cQ := by
  rw [coe_centToShat]
  exact (short_quadratic_involution_data.1).symm

theorem exists_lift_of_conj
    (hG : Gmat = AutO) {c : Shat}
    (hc : ∃ g : Shat, (c : Dfull) = (g : Dfull)⁻¹ * cQ * g) :
    ∃ ĉ : cent tGriess, centToShat hG ĉ = c ∧ (ĉ : MGriess) * ĉ = 1 ∧
      IsConj tGriess (ĉ : MGriess) := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨ĝ, rfl⟩ := centToShat_surjective hG g
  refine ⟨ĝ⁻¹ * uGriessCent * ĝ, Subtype.ext ?_, ?_, ?_⟩
  · rw [hg]
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, centToShat_uGriessCent]
  · show ((ĝ : MGriess)⁻¹ * uGriess * ĝ) * ((ĝ : MGriess)⁻¹ * uGriess * ĝ) = 1
    calc ((ĝ : MGriess)⁻¹ * uGriess * ĝ) * ((ĝ : MGriess)⁻¹ * uGriess * ĝ)
        = (ĝ : MGriess)⁻¹ * (uGriess * uGriess) * ĝ := by group
      _ = 1 := by rw [uGriess_mul_self]; group
  · refine shapeSix_isConj_tGriess_uGriess.trans (isConj_iff.2 ⟨(ĝ : MGriess)⁻¹, ?_⟩)
    show (ĝ : MGriess)⁻¹ * uGriess * ((ĝ : MGriess)⁻¹)⁻¹ = (ĝ : MGriess)⁻¹ * uGriess * ĝ
    rw [inv_inv]

end CFSG.Monster.Existence
