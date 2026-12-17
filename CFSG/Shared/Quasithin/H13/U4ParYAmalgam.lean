module

public import CFSG.Quasithin.H13.U4ParLine
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Quasithin.H13.U4ParYAmalgam

namespace CFSG.Quasithin.H13.Sec53F.Unit
open Matrix
open CFSG.Quasithin
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Quasithin.H13.U4Par
variable {m : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 m K)

public theorem centerOf_perfectCore_parP2_eq_bot (hm : 2 ≤ m) : centerOf (perfectCore (parP2 h)) = ⊥ := by
  have := h.charP
  rw [eq_bot_iff]
  rintro x ⟨hxL, hxC⟩
  have hxH : x ∈ parH2 h := perfectCore_parP2_le_parH2 h hxL
  have hxC' := Subgroup.mem_centralizer_iff.mp hxC
  have hcen : rho2F h ⟨x, hxH⟩ ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [Subgroup.mem_center_iff]
    intro A
    have hA : lev2Hom h A ∈ perfectCore (parP2 h) := lev2Hom_range_le_perfectCore h ⟨A, rfl⟩
    have hcomm : lev2Hom h A * x = x * lev2Hom h A := hxC' _ hA
    have h1 := congrArg (rho2F h) (Subtype.ext hcomm : (⟨lev2Hom h A, lev2Hom_le_parH2 h ⟨A, rfl⟩⟩ :
      parH2 h) * ⟨x, hxH⟩ = ⟨x, hxH⟩ * ⟨lev2Hom h A, lev2Hom_le_parH2 h ⟨A, rfl⟩⟩)
    rw [map_mul, map_mul, rho2F_lev2Hom] at h1
    exact h1
  rw [center_specialLinear_two_eq_bot K, Subgroup.mem_bot] at hcen
  have hrho : rho2 h x = 1 := by
    have := congrArg Subtype.val hcen
    exact this
  have hxQ : x ∈ radQ2 h := mem_radQ2_of_rho2 h (parH2_le_parP2 h hxH) hrho
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_torus_param h hm
  set d : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![c, 0; 0, c⁻¹], by simp [det_fin_two_of, hc0]⟩ with hd
  have hdL : lev2Hom h d ∈ perfectCore (parP2 h) := lev2Hom_range_le_perfectCore h ⟨d, rfl⟩
  have hcomm : x * lev2Hom h d = lev2Hom h d * x := (hxC' _ hdL).symm
  exact Subgroup.mem_bot.mpr (eq_one_of_comm_lev2 h hc0 hc1 hc2 (d := d) rfl hxQ hcomm)

end CFSG.Quasithin.H13.Sec53F.Unit
