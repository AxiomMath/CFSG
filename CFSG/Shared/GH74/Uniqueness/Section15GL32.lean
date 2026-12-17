module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.GH74.Uniqueness.Section15GL32
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Data.ZMod.Basic

namespace CFSG.Quasithin.Q8D8Rec

open CFSG.GH74.Uniqueness.Section15GL32 in
public theorem q8d8_d8_hom {W : Type} [Group W] {z u v : W} (hzz : z * z = 1) (hz1 : z ≠ 1)
    (hzu : z * u = u * z) (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = z * (v * u)) :
    ∃ f : DihedralGroup 4 →* W, Function.Injective f ∧
      (∀ k : ZMod 4, f (DihedralGroup.r k) = (u * v) ^ k.val) ∧
      (∀ k : ZMod 4, f (DihedralGroup.sr k) = u * (u * v) ^ k.val) := by
  have hr2 : u * v * (u * v) = z := q8d8_uv_sq hzz hzu hu hv huv
  have ha4 : (u * v) ^ 4 = 1 := by
    rw [show (u * v) ^ 4 = (u * v * (u * v)) * (u * v * (u * v)) by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq], hr2, hzz]
  have hba : u * (u * v) * u = (u * v)⁻¹ := by
    have hu' : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
    have hv' : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv
    rw [mul_inv_rev, hu', hv']
    calc u * (u * v) * u = (u * u) * v * u := by simp only [mul_assoc]
      _ = v * u := by rw [hu, one_mul]
  refine ⟨dihedralLift (u * v) u ha4 hu hba, ?_, fun k => rfl, fun k => rfl⟩
  · rw [injective_iff_map_eq_one]
    rintro (k | k) hk
    · have hk' : (u * v) ^ k.val = 1 := (dihedralLift_r (u * v) u ha4 hu hba k).symm.trans hk
      rw [q8d8_pow_val_eq_one hzz hz1 hr2 hk']
      exact DihedralGroup.one_def.symm
    · exfalso
      have hk' : u * (u * v) ^ k.val = 1 :=
        (dihedralLift_sr (u * v) u ha4 hu hba k).symm.trans hk
      have hy' : u = ((u * v) ^ k.val)⁻¹ := eq_inv_of_mul_eq_one_left hk'
      have hc : Commute u (u * v) := by
        have h := (Commute.pow_self (u * v) k.val).inv_left
        rw [← hy'] at h
        exact h
      have hvu' : v * u = u * v := by
        have h1 : u * (u * v) = (u * v) * u := hc.eq
        calc v * u = (u * u) * v * u := by rw [hu, one_mul]
          _ = u * (u * v) * u := by simp only [mul_assoc]
          _ = (u * v) * u * u := by rw [h1]
          _ = u * v := by rw [mul_assoc, hu, mul_one]
      exact hz1 (q8d8_eq_one_of_commute huv hvu')

end CFSG.Quasithin.Q8D8Rec
