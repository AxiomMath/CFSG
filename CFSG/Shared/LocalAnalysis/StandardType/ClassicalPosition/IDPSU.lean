module

public import CFSG.LieType.BorelTits.UnitaryForm
public import CFSG.LieType.Universal.Unitary.Basic
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
import CFSG.LocalAnalysis.StandardType.ClassicalPosition.IDPSU
import CFSG.LocalAnalysis.StandardType.ClassicalPosition.StepACore
import CFSG.Mathlib.SetTheory.Cardinal.Finite

namespace CFSG.StandardType.FieldTwoPSU
open CFSG.LieType.Universal
open CFSG.StandardType.ClassicalPosition
open scoped Matrix

public theorem odd_orderOf_lift {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ}
    (hc : Nat.card K = (2 ^ f) ^ 2) (hn : 3 ≤ n) (hf : 1 ≤ f) {X : Type} [Group X]
    (ψ : ↥(Unitary.SU (CFSG.LieType.BorelTits.unitaryInvolution K 2 f) n) →* X)
    (hψ : ψ.ker ≤ Subgroup.center _) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : X}
    (hdp : d ^ p = 1) {s : GL (Fin n) K}
    (hs : IsGLLift (Unitary.SU (CFSG.LieType.BorelTits.unitaryInvolution K 2 f) n).subtype
      ψ s d) :
    Odd (orderOf s) := by
  have : Fintype K := Fintype.ofFinite K
  have hsp : IsGLLift (Unitary.SU (CFSG.LieType.BorelTits.unitaryInvolution K 2 f) n).subtype
      ψ (s ^ p) 1 := by
    have h := hs.pow p
    rwa [hdp] at h
  obtain ⟨c, hc_eq⟩ := isGLLift_unique_PSU hc n ψ hψ hsp isGLLift_one
  have hsmat : (s : Matrix (Fin n) (Fin n) K) ^ p = Matrix.scalar (Fin n) c := by
    have h := hc_eq
    rw [inv_one, one_mul] at h
    simpa only [Units.val_pow_eq_pow_val] using h
  have hcne : c ≠ 0 := by
    have hunit : IsUnit ((s : Matrix (Fin n) (Fin n) K) ^ p) := IsUnit.pow p ⟨s, rfl⟩
    have hm : IsUnit ((Matrix.scalar (Fin n) c : Matrix (Fin n) (Fin n) K).det) := by
      rw [← hsmat]
      exact (Matrix.isUnit_iff_isUnit_det
        (A := (s : Matrix (Fin n) (Fin n) K) ^ p)).mp hunit
    have hdet : (Matrix.scalar (Fin n) c : Matrix (Fin n) (Fin n) K).det = c ^ n := by
      rw [Matrix.scalar_apply, Matrix.det_diagonal]
      simp [Finset.prod_const, Fintype.card_fin]
    rw [hdet] at hm
    have hn0 : n ≠ 0 := by omega
    exact ((isUnit_pow_iff (a := c) (n := n) hn0).mp hm).ne_zero
  let u : Kˣ := Units.mk0 c hcne
  have hspu : s ^ p = Matrix.GeneralLinearGroup.scalar (Fin n) u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hsmat, Matrix.GeneralLinearGroup.coe_scalar]
    rfl
  have hpow1 : s ^ (p * orderOf u) = 1 := by
    rw [pow_mul, hspu, ← map_pow, pow_orderOf_eq_one, map_one]
  have hdvd : orderOf s ∣ p * orderOf u := orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hoddF : Odd (Nat.card K - 1) := psu_odd_card_sub_one hc hf
  have hu_pow : u ^ (Nat.card K - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one (u : K) (Units.ne_zero u)
  have hodd_u : Odd (orderOf u) :=
    Odd.of_dvd_nat hoddF (orderOf_dvd_iff_pow_eq_one.mpr hu_pow)
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  exact Odd.of_dvd_nat (Nat.odd_mul.mpr ⟨hodd_p, hodd_u⟩) hdvd

end CFSG.StandardType.FieldTwoPSU
