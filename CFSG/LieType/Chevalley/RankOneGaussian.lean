module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

public noncomputable section

namespace CFSG.LieType.Chevalley

open Matrix

variable {K : Type*} [Field K]

abbrev SL2 (K : Type*) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

@[expose] def uSL (s : K) : SL2 K := ⟨!![1, s; 0, 1], by simp [det_fin_two]⟩

@[expose] def vSL (s : K) : SL2 K := ⟨!![1, 0; s, 1], by simp [det_fin_two]⟩

@[expose] def HSL (t : Kˣ) : SL2 K := ⟨!![(t : K), 0; 0, ((t⁻¹ : Kˣ) : K)], by simp [det_fin_two]⟩

@[expose] def WSL : SL2 K := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

theorem coe_uSL (s : K) : ((uSL s : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![1, s; 0, 1] := rfl

theorem coe_vSL (s : K) : ((vSL s : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![1, 0; s, 1] := rfl

theorem coe_HSL (t : Kˣ) :
    ((HSL t : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![(t : K), 0; 0, ((t⁻¹ : Kˣ) : K)] := rfl

theorem coe_WSL : ((WSL : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] := rfl

theorem det_SL2 (g : SL2 K) :
    (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
  have := g.2
  rwa [det_fin_two] at this

theorem SL2_apply_zero_zero_ne_zero {g : SL2 K} (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := fun ha => by
  have := det_SL2 g
  rw [ha, hc] at this
  simp at this

theorem SL2_ext {g g' : SL2 K}
    (h00 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = (g' : Matrix (Fin 2) (Fin 2) K) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) K) 0 1 = (g' : Matrix (Fin 2) (Fin 2) K) 0 1)
    (h10 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = (g' : Matrix (Fin 2) (Fin 2) K) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = (g' : Matrix (Fin 2) (Fin 2) K) 1 1) : g = g' := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem eq_HSL_mul_uSL {g : SL2 K} (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    g = HSL (Units.mk0 _ (SL2_apply_zero_zero_ne_zero hc)) *
      uSL ((g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) := by
  have ha := SL2_apply_zero_zero_ne_zero hc
  have hdet := det_SL2 g
  rw [hc, mul_zero, sub_zero] at hdet
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc]
  · field_simp
  · field_simp
    linear_combination hdet

theorem eq_uSL_mul_HSL_mul_WSL_mul_uSL {g : SL2 K}
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    g = uSL ((g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0) *
      HSL (Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) * WSL *
      uSL ((g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0) := by
  have hdet := det_SL2 g
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, coe_uSL, coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
    linear_combination -hdet
  · field_simp
  · field_simp

section Gauss

variable {A : Type*} [Group A] (x : Multiplicative K →* A) (h : Kˣ →* A) (n : A)

open _root_.Classical in
@[expose] def gaussFun (g : SL2 K) : A :=
  if hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 then
    h (Units.mk0 _ (SL2_apply_zero_zero_ne_zero hc)) *
      x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 1 /
        (g : Matrix (Fin 2) (Fin 2) K) 0 0))
  else
    x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 0 /
        (g : Matrix (Fin 2) (Fin 2) K) 1 0)) *
      h (Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) * n *
      x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 1 1 /
        (g : Matrix (Fin 2) (Fin 2) K) 1 0))

variable {x h n}

theorem gaussFun_of_eq {g : SL2 K} (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) {a : Kˣ}
    (ha : (a : K) = (g : Matrix (Fin 2) (Fin 2) K) 0 0) {b : K}
    (hb : b = (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) :
    gaussFun x h n g = h a * x (Multiplicative.ofAdd b) := by
  rw [gaussFun, dite_eq_left hc, hb,
    show Units.mk0 _ (SL2_apply_zero_zero_ne_zero hc) = a from Units.ext ha.symm]

theorem gaussFun_of_ne {g : SL2 K} (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) {a d : K}
    (ha : a = (g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0) {t : Kˣ}
    (ht : (t : K) = -1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
    (hd : d = (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0) :
    gaussFun x h n g =
      x (Multiplicative.ofAdd a) * h t * n * x (Multiplicative.ofAdd d) := by
  rw [gaussFun, dite_eq_right hc, ha, hd,
    show Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
      (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc) = t from Units.ext ht.symm]

structure GaussRel (x : Multiplicative K →* A) (h : Kˣ →* A) (n : A) : Prop where
  conj_x : ∀ (t : Kˣ) (s : K), h t * x (Multiplicative.ofAdd s) * (h t)⁻¹ =
    x (Multiplicative.ofAdd ((t : K) ^ 2 * s))
  sq_n : n ^ 2 = h (-1)
  conj_h : ∀ t : Kˣ, n * h t * n⁻¹ = h t⁻¹
  gauss : ∀ (s : K) (hs : s ≠ 0), n * x (Multiplicative.ofAdd s) * n =
    x (Multiplicative.ofAdd (-s⁻¹)) * h (Units.mk0 (-s⁻¹) (neg_ne_zero.2 (inv_ne_zero hs))) * n *
      x (Multiplicative.ofAdd (-s⁻¹))

theorem gaussFun_one : gaussFun x h n (1 : SL2 K) = 1 := by
  rw [gaussFun_of_eq (a := 1) (b := 0) (by simp) (by simp) (by simp)]
  simp

variable (hR : GaussRel x h n)
include hR

theorem GaussRel.h_mul_x (t : Kˣ) (s : K) :
    h t * x (Multiplicative.ofAdd s) = x (Multiplicative.ofAdd ((t : K) ^ 2 * s)) * h t := by
  rw [← hR.conj_x, inv_mul_cancel_right]

theorem GaussRel.x_mul_h (t : Kˣ) (s : K) :
    x (Multiplicative.ofAdd s) * h t =
      h t * x (Multiplicative.ofAdd (((t : K)⁻¹) ^ 2 * s)) := by
  rw [hR.h_mul_x]
  congr 3
  have ht := t.ne_zero
  field_simp

theorem GaussRel.n_mul_h (t : Kˣ) : n * h t = h t⁻¹ * n := by
  rw [← hR.conj_h, inv_mul_cancel_right]

theorem gaussFun_uSL_mul (s : K) (g : SL2 K) :
    gaussFun x h n (uSL s * g) = x (Multiplicative.ofAdd s) * gaussFun x h n g := by
  have hdet := det_SL2 g
  have e00 : ((uSL s * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 + s * (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : ((uSL s * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 + s * (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : ((uSL s * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : ((uSL s * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have ha := SL2_apply_zero_zero_ne_zero hc
    rw [hc, mul_zero, sub_zero] at hdet
    have hd : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hdet
    rw [gaussFun_of_eq (g := uSL s * g) (by rw [e10]; exact hc) (a := Units.mk0 _ ha)
        (by rw [e00, hc, mul_zero, add_zero]; rfl)
        (b := (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0 +
          ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ ^ 2 * s)
        (by
          rw [e00, e01, hc, mul_zero, add_zero, hd]
          field_simp),
      gaussFun_of_eq hc (a := Units.mk0 _ ha) rfl rfl, ← mul_assoc, hR.x_mul_h, mul_assoc,
      ← map_mul, ← ofAdd_add, Units.val_mk0, add_comm]
  · rw [gaussFun_of_ne (g := uSL s * g) (by rw [e10]; exact hc)
        (a := s + (g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (by rw [e00, e10]; field_simp; ring)
        (t := Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
          (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) (by rw [e10]; rfl)
        (d := (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (by rw [e10, e11]),
      gaussFun_of_ne hc rfl (t := Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) rfl rfl, ofAdd_add, map_mul]
    simp only [mul_assoc]

theorem gaussFun_HSL_mul (t : Kˣ) (g : SL2 K) :
    gaussFun x h n (HSL t * g) = h t * gaussFun x h n g := by
  have ht0 : (t : K) ≠ 0 := t.ne_zero
  have e00 : ((HSL t * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 0 =
      t * (g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : ((HSL t * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 =
      t * (g : Matrix (Fin 2) (Fin 2) K) 0 1 := by
    simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : ((HSL t * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (t : K)⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : ((HSL t * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 1 =
      (t : K)⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have ha := SL2_apply_zero_zero_ne_zero hc
    rw [gaussFun_of_eq (g := HSL t * g) (by rw [e10, hc, mul_zero]) (a := t * Units.mk0 _ ha)
        (by rw [e00]; rfl)
        (b := (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0)
        (by rw [e00, e01]; field_simp),
      gaussFun_of_eq hc (a := Units.mk0 _ ha) rfl rfl, map_mul, mul_assoc]
  · have hc' : (t : K)⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero ht0) hc
    rw [gaussFun_of_ne (g := HSL t * g) (by rw [e10]; exact hc')
        (a := (t : K) ^ 2 *
          ((g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0))
        (by rw [e00, e10]; field_simp)
        (t := t * Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
          (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc))
        (by rw [e10, Units.val_mul, Units.val_mk0]; field_simp)
        (d := (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (by rw [e10, e11]; field_simp),
      gaussFun_of_ne hc rfl (t := Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) rfl rfl, map_mul h,
      ← mul_assoc (x _) (h t), ← hR.h_mul_x]
    simp only [mul_assoc]

theorem gaussFun_WSL_mul (g : SL2 K) : gaussFun x h n (WSL * g) = n * gaussFun x h n g := by
  have hdet := det_SL2 g
  have e00 : ((WSL * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    simp [coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : ((WSL * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    simp [coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : ((WSL * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      -(g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    simp [coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : ((WSL * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 1 =
      -(g : Matrix (Fin 2) (Fin 2) K) 0 1 := by
    simp [coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have ha := SL2_apply_zero_zero_ne_zero hc
    rw [gaussFun_of_ne (g := WSL * g) (by rw [e10]; exact neg_ne_zero.2 ha) (a := 0)
        (by rw [e00, e10, hc, zero_div]) (t := (Units.mk0 _ ha)⁻¹)
        (by rw [e10, Units.val_inv_eq_inv_val, Units.val_mk0, neg_div_neg_eq, one_div])
        (d := (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0)
        (by rw [e10, e11, neg_div_neg_eq]),
      gaussFun_of_eq hc (a := Units.mk0 _ ha) rfl rfl, ofAdd_zero, map_one, one_mul,
      ← mul_assoc n, hR.n_mul_h]
  · by_cases ha : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0
    · rw [gaussFun_of_eq (g := WSL * g) (by rw [e10, ha, neg_zero]) (a := Units.mk0 _ hc)
          (by rw [e00]; rfl)
          (b := (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
          (by rw [e00, e01]),
        gaussFun_of_ne hc (a := 0) (by rw [ha, zero_div])
          (t := Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
            (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) rfl rfl,
        ofAdd_zero, map_one, one_mul, ← mul_assoc n, ← mul_assoc n, hR.n_mul_h,
        mul_assoc _ n n, ← sq, hR.sq_n, ← map_mul]
      congr 2
      refine Units.ext ?_
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_neg,
        Units.val_one]
      field_simp
    · set σ := (g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0 with hσdef
      have hσ : σ ≠ 0 := div_ne_zero ha hc
      set u1 : Kˣ := Units.mk0 (-σ⁻¹) (neg_ne_zero.2 (inv_ne_zero hσ))
      set u2 : Kˣ := Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)
      set u3 : Kˣ := Units.mk0 (-(g : Matrix (Fin 2) (Fin 2) K) 1 0) (neg_ne_zero.2 hc)
      have hu23 : u2 = u3⁻¹ := Units.ext (by
        simp only [u2, u3, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp)
      have hconj : n⁻¹ * h u2 * n = h u3 := by
        rw [hu23, ← hR.conj_h u3]
        group
      have hw : u1 * u3⁻¹ = (Units.mk0 _ ha)⁻¹ := Units.ext (by
        simp only [u1, u3, σ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp)
      have hp : ((u3 : K)⁻¹) ^ 2 * -σ⁻¹ +
          (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0 =
          (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
        simp only [u3, σ, Units.val_mk0]
        field_simp
        linear_combination hdet
      rw [gaussFun_of_ne (g := WSL * g) (by rw [e10]; exact neg_ne_zero.2 ha) (a := -σ⁻¹)
          (by rw [e00, e10, hσdef]; field_simp) (t := (Units.mk0 _ ha)⁻¹)
          (by rw [e10, Units.val_inv_eq_inv_val, Units.val_mk0, neg_div_neg_eq, one_div])
          (d := (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0)
          (by rw [e10, e11, neg_div_neg_eq]),
        gaussFun_of_ne hc rfl (t := u2) rfl rfl]
      calc x (Multiplicative.ofAdd (-σ⁻¹)) * h (Units.mk0 _ ha)⁻¹ * n *
            x (Multiplicative.ofAdd
              ((g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0))
          = x (Multiplicative.ofAdd (-σ⁻¹)) * h u1 * (h u3⁻¹ * n) *
            x (Multiplicative.ofAdd (((u3 : K)⁻¹) ^ 2 * -σ⁻¹ +
              (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
            rw [hp, ← hw, map_mul]
            group
        _ = x (Multiplicative.ofAdd (-σ⁻¹)) * h u1 * n *
            (h u3 * x (Multiplicative.ofAdd (((u3 : K)⁻¹) ^ 2 * -σ⁻¹))) *
            x (Multiplicative.ofAdd
              ((g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
            rw [← hR.n_mul_h, ofAdd_add, map_mul]
            group
        _ = (x (Multiplicative.ofAdd (-σ⁻¹)) * h u1 * n * x (Multiplicative.ofAdd (-σ⁻¹))) *
            h u3 * x (Multiplicative.ofAdd
              ((g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
            rw [← hR.x_mul_h]
            group
        _ = (n * x (Multiplicative.ofAdd σ) * n) * (n⁻¹ * h u2 * n) *
            x (Multiplicative.ofAdd
              ((g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
            rw [hR.gauss σ hσ, hconj]
        _ = _ := by simp only [mul_assoc, mul_inv_cancel_left, hσdef]

end Gauss

theorem SL2_induction {p : SL2 K → Prop} (hmul : ∀ g g', p g → p g' → p (g * g'))
    (hu : ∀ s, p (uSL s)) (hH : ∀ t, p (HSL t)) (hW : p WSL) (g : SL2 K) : p g := by
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · rw [eq_HSL_mul_uSL hc]
    exact hmul _ _ (hH _) (hu _)
  · rw [eq_uSL_mul_HSL_mul_WSL_mul_uSL hc]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hu _) (hH _)) hW) (hu _)

theorem vSL_eq (s : K) : vSL s = WSL * uSL (-s) * WSL⁻¹ := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_vSL, coe_uSL, coe_WSL, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

theorem exceptional_rank_one_Gaussian_realization {A : Type*} [Group A]
    (x : Multiplicative K →* A) (h : Kˣ →* A) (n : A)
    (hx : ∀ (t : Kˣ) (s : K), h t * x (Multiplicative.ofAdd s) * (h t)⁻¹ =
      x (Multiplicative.ofAdd ((t : K) ^ 2 * s)))
    (hn2 : n ^ 2 = h (-1)) (hnh : ∀ t : Kˣ, n * h t * n⁻¹ = h t⁻¹)
    (hgauss : ∀ (s : K) (hs : s ≠ 0), n * x (Multiplicative.ofAdd s) * n =
      x (Multiplicative.ofAdd (-s⁻¹)) * h (Units.mk0 (-s⁻¹) (neg_ne_zero.2 (inv_ne_zero hs))) *
        n * x (Multiplicative.ofAdd (-s⁻¹))) :
    ∃ ρ : SL2 K →* A,
      ((∀ s, ρ (uSL s) = x (Multiplicative.ofAdd s)) ∧ (∀ t, ρ (HSL t) = h t) ∧ ρ WSL = n) ∧
      (∀ ρ' : SL2 K →* A, (∀ s, ρ' (uSL s) = x (Multiplicative.ofAdd s)) →
        (∀ t, ρ' (HSL t) = h t) → ρ' WSL = n → ρ' = ρ) ∧
      ρ.range = Subgroup.closure (Set.range x ∪ Set.range h ∪ {n}) ∧
      Subgroup.closure (Set.range x ∪ Set.range h ∪ {n}) =
        Subgroup.closure (Set.range x ∪ {n}) ∧
      (∀ s, ρ (vSL s) = n * x (Multiplicative.ofAdd (-s)) * n⁻¹) ∧
      (∀ (g : SL2 K) (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0),
        ρ g = h (Units.mk0 _ (SL2_apply_zero_zero_ne_zero hc)) *
          x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 1 /
            (g : Matrix (Fin 2) (Fin 2) K) 0 0))) ∧
      ∀ (g : SL2 K) (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0),
        ρ g = x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 0 /
            (g : Matrix (Fin 2) (Fin 2) K) 1 0)) *
          h (Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
            (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)) * n *
          x (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 1 1 /
            (g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
  have hR : GaussRel x h n := ⟨hx, hn2, hnh, hgauss⟩
  have hu1 : ∀ s, gaussFun x h n (uSL s) = x (Multiplicative.ofAdd s) := fun s => by
    simpa [gaussFun_one] using gaussFun_uSL_mul hR s 1
  have hH1 : ∀ t, gaussFun x h n (HSL t) = h t := fun t => by
    simpa [gaussFun_one] using gaussFun_HSL_mul hR t 1
  have hW1 : gaussFun x h n WSL = n := by
    simpa [gaussFun_one] using gaussFun_WSL_mul hR 1
  have hmul : ∀ g g', gaussFun x h n (g * g') = gaussFun x h n g * gaussFun x h n g' := by
    intro g
    induction g using SL2_induction with
    | hmul a b ha hb =>
      intro g'
      rw [mul_assoc, ha, hb, ha, mul_assoc]
    | hu s => exact fun g' => by rw [gaussFun_uSL_mul hR, hu1]
    | hH t => exact fun g' => by rw [gaussFun_HSL_mul hR, hH1]
    | hW => exact fun g' => by rw [gaussFun_WSL_mul hR, hW1]
  let ρ : SL2 K →* A :=
    { toFun := gaussFun x h n
      map_one' := gaussFun_one
      map_mul' := hmul }
  have hS : Set.range x ∪ Set.range h ∪ {n} ⊆ ρ.range := by
    rintro _ ((⟨s, rfl⟩ | ⟨t, rfl⟩) | rfl)
    · exact ⟨uSL s.toAdd, hu1 _⟩
    · exact ⟨HSL t, hH1 t⟩
    · exact ⟨WSL, hW1⟩
  refine ⟨ρ, ⟨hu1, hH1, hW1⟩, fun ρ' hu' hH' hW' => ?_, ?_, ?_, fun s => ?_,
    fun g hc => gaussFun_of_eq hc rfl rfl, fun g hc => gaussFun_of_ne hc rfl rfl rfl⟩
  · ext g
    induction g using SL2_induction with
    | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | hu s => exact (hu' s).trans (hu1 s).symm
    | hH t => exact (hH' t).trans (hH1 t).symm
    | hW => exact hW'.trans hW1.symm
  · refine le_antisymm ?_ ((Subgroup.closure_le _).2 hS)
    rintro _ ⟨g, rfl⟩
    induction g using SL2_induction with
    | hmul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | hu s => exact Subgroup.subset_closure (Or.inl (Or.inl ⟨_, (hu1 s).symm⟩))
    | hH t => exact Subgroup.subset_closure (Or.inl (Or.inr ⟨_, (hH1 t).symm⟩))
    | hW => exact Subgroup.subset_closure (Or.inr hW1)
  · refine le_antisymm ((Subgroup.closure_le _).2 ?_)
      (Subgroup.closure_mono (Set.union_subset_union_left _ Set.subset_union_left))
    rintro _ ((⟨s, rfl⟩ | ⟨t, rfl⟩) | rfl)
    · exact Subgroup.subset_closure (Or.inl ⟨s, rfl⟩)
    ·
      have hs : -((t : K)⁻¹) ≠ 0 := neg_ne_zero.2 (inv_ne_zero t.ne_zero)
      have key := hgauss (-((t : K)⁻¹)) hs
      have ht : Units.mk0 (-(-((t : K)⁻¹))⁻¹) (neg_ne_zero.2 (inv_ne_zero hs)) = t :=
        Units.ext (by simp)
      rw [ht] at key
      have hmem : ∀ c : K, x (Multiplicative.ofAdd c) ∈
          Subgroup.closure (Set.range x ∪ {n}) := fun c =>
        Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
      have hn : n ∈ Subgroup.closure (Set.range x ∪ {n}) := Subgroup.subset_closure (Or.inr rfl)
      have heq : h t = (x (Multiplicative.ofAdd (-(-((t : K)⁻¹))⁻¹)))⁻¹ *
          (n * x (Multiplicative.ofAdd (-((t : K)⁻¹))) * n) *
          (x (Multiplicative.ofAdd (-(-((t : K)⁻¹))⁻¹)))⁻¹ * n⁻¹ := by
        rw [key]
        group
      rw [heq]
      exact mul_mem (mul_mem (mul_mem (inv_mem (hmem _)) (mul_mem (mul_mem hn (hmem _)) hn))
        (inv_mem (hmem _))) (inv_mem hn)
    · exact Subgroup.subset_closure (Or.inr rfl)
  · change gaussFun x h n (vSL s) = _
    rw [vSL_eq, hmul, hmul, hW1, hu1,
      show gaussFun x h n WSL⁻¹ = n⁻¹ from (map_inv ρ WSL).trans (congrArg _ hW1)]

end CFSG.LieType.Chevalley

end

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.LieType.Chevalley
open scoped Matrix MatrixGroups
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem sl2_map_HSL (Fr : L →+* L) (ζ : Lˣ) :
    Matrix.SpecialLinearGroup.map Fr (HSL ζ) = HSL (Units.map Fr.toMonoidHom ζ) := by
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, coe_HSL, coe_HSL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.LieType.Chevalley
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.G2D4Models.scalar_of_commute_uv (M : Matrix (Fin 2) (Fin 2) K)
    (hu : M * (uSL (1 : K) : Matrix (Fin 2) (Fin 2) K) = (uSL (1 : K) : Matrix (Fin 2) (Fin 2) K) * M)
    (hv : M * (vSL (1 : K) : Matrix (Fin 2) (Fin 2) K) = (vSL (1 : K) : Matrix (Fin 2) (Fin 2) K) * M) :
    ∃ μ : K, M = μ • (1 : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, M = !![a, b; c, d] :=
    ⟨M 0 0, M 0 1, M 1 0, M 1 1, Matrix.eta_fin_two M⟩
  have h1 := congrFun (congrFun hu 0) 0
  have h2 := congrFun (congrFun hu 0) 1
  have h3 := congrFun (congrFun hv 0) 0
  simp [coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  have hd : d = a := by linear_combination -h2
  refine ⟨a, ?_⟩
  subst h1; subst h3; subst hd
  ext i j; fin_cases i <;> fin_cases j <;> simp

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.StandardType.TableBExc.E6Three
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem coe_uvSL (h2 : (2 : K) = 0) :
    ((uSL (1 : K) * vSL 1 : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 1] := by
  have h11 : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [uSL, vSL, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

end CFSG.StandardType.TableBExc.E6Three

namespace CFSG.StandardType.TypeA
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
public theorem hsl_mul (a b : Kˣ) : (HSL (a * b) : SL2 K) = HSL a * HSL b := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]

end CFSG.StandardType.TypeA

namespace CFSG.LocalAnalysis.ComponentInitial.FieldFourCover
open Matrix
open CFSG.LieType.Chevalley
open scoped commutatorElement
variable {k : Type} [Field k]

public theorem _root_.CFSG.RankThree.PartOne.HSL_mul_HSL' (l l' : kˣ) : HSL l * HSL l' = HSL (l * l') := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end CFSG.LocalAnalysis.ComponentInitial.FieldFourCover

namespace CFSG.LocalAnalysis.GLTheoremA.S267.BadExc
open CFSG.LieType.Chevalley
variable {L : Type} [Field L]

end CFSG.LocalAnalysis.GLTheoremA.S267.BadExc

namespace CFSG.SeitzReduction.EPilot
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem coe_uSL_one_mul_vSL_one [CharP K 2] :
    ((uSL (1 : K) * vSL 1 : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 1] := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_vSL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2]

end CFSG.SeitzReduction.EPilot

namespace CFSG.OddStandard.HigherRank.F3
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public theorem coe_HSL_neg_one : ((HSL (-1 : Fˣ) : SL2 F) : Matrix (Fin 2) (Fin 2) F) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HSL]

end CFSG.OddStandard.HigherRank.F3

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

public theorem HSL_neg_one_sq : (HSL (-1 : Kˣ) : SL2 K) * HSL (-1) = 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.ComponentClassification.ExcSelector
open CFSG
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.Levi.HSL_neg_one_eq_neg_one_A2 : HSL (-1 : Kˣ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HSL]

end CFSG.ComponentClassification.ExcSelector

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux
open CFSG.LieType.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem coe_comm_vSL_uSL (s t : K) :
    ((⁅vSL s, uSL t⁆ : SL2 K) : Matrix (Fin 2) (Fin 2) K) =
      !![1 - s * t, s * t ^ 2; -(s ^ 2 * t), 1 + s * t + s ^ 2 * t ^ 2] := by
  rw [commutatorElement_def]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vSL, uSL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux

namespace CFSG.RankThree.PartOne.KLR
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type*} [Field K]

public theorem _root_.CFSG.LieType.Chevalley.WSL_eq_uSL_vSL_uSL : (WSL : SL2 K) = uSL 1 * vSL (-1) * uSL 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, coe_vSL, coe_WSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]

end CFSG.RankThree.PartOne.KLR

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.G2D4Models.uSL_zero_tt : (uSL (0 : K) : SL2 K) = 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [coe_uSL]

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.LieType.Chevalley.E6GraphRootSL2
open Matrix
variable {F : Type} [Field F]

public theorem entry_mul (A B : SL2 F) (i j : Fin 2) :
    ((A * B : SL2 F) : Matrix (Fin 2) (Fin 2) F) i j =
      (A : Matrix (Fin 2) (Fin 2) F) i 0 * (B : Matrix (Fin 2) (Fin 2) F) 0 j +
        (A : Matrix (Fin 2) (Fin 2) F) i 1 * (B : Matrix (Fin 2) (Fin 2) F) 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.LieType.Chevalley.E6GraphRootSL2

namespace CFSG.RankThree.CentralLift.LinearRoots
open Matrix
open scoped commutatorElement
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
variable {k : Type} [Field k]

public theorem uSL_add (a b : k) : uSL (a + b) = uSL a * uSL b := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun x y => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_uSL, coe_uSL]
  fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

end CFSG.RankThree.CentralLift.LinearRoots

namespace CFSG.RankThree.PartOne.KF4
open CFSG.LieType.Chevalley
open Matrix
open scoped MatrixGroups
variable {L : Type} [Field L]

public theorem WSL_mul_vSL_mul_inv (c : L) : (WSL : SL(2, L)) * vSL c * WSL⁻¹ = uSL (-c) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_WSL,
    coe_uSL, coe_vSL, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.RankThree.PartOne.KF4

namespace CFSG.LocalAnalysis.EvenBN.LinearThree
open CFSG.LieType.Chevalley (SL2 uSL vSL HSL WSL)
open scoped commutatorElement

public theorem WSL_conj_uSL {K : Type} [Field K] (s : K) : (WSL * uSL s * WSL⁻¹ : SL2 K) = vSL (-s) := by
  rw [CFSG.LieType.Chevalley.vSL_eq, neg_neg]

end CFSG.LocalAnalysis.EvenBN.LinearThree

namespace CFSG.LieType.Chevalley
variable {k : Type} [Field k]

public theorem _root_.CFSG.Walter.Ree.Model.WSL_mul_self : (WSL : SL2 k) * WSL = -1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_WSL, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.LieType.Chevalley

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding
open CFSG.LieType.Chevalley
variable {L : Type} [Field L]

public theorem _root_.CFSG.LieType.Chevalley.WSL_eq_uSL_mul_vSL_mul_uSL : (WSL : SL2 L) = uSL 1 * vSL (-1) * uSL 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WSL, uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding

namespace CFSG.LocalAnalysis.EvenBN.LinearThree
open CFSG.LieType.Chevalley (SL2 uSL vSL HSL WSL)
open scoped commutatorElement

end CFSG.LocalAnalysis.EvenBN.LinearThree

namespace CFSG.StandardType
open CFSG
open CFSG.LieType.Chevalley

public theorem ggKGEj_uSL_sq {K : Type} [Field K] [CharP K 2] (c : K) :
    uSL c * uSL c = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uSL, Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.LieType.Chevalley

public theorem ggKGEj_vSL_sq {K : Type} [Field K] [CharP K 2] (c : K) :
    vSL c * vSL c = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vSL, Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

end CFSG.StandardType

namespace CFSG.LieType.Chevalley
open Matrix
variable {L : Type} {K : Type} [Field L] [Field K] (f : L →+* K)

public theorem map_WSL : SpecialLinearGroup.map f WSL = WSL :=
  SL2_ext (by simp [coe_WSL]) (by simp [coe_WSL]) (by simp [coe_WSL]) (by simp [coe_WSL])

end CFSG.LieType.Chevalley

namespace CFSG.RankThree.CentralLiftSO.Lift
open Matrix
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
variable {k : Type} [Field k]

public theorem vSL_zero : vSL (0 : k) = 1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun x y => ?_
  rw [coe_vSL]
  fin_cases x <;> fin_cases y <;> simp

end CFSG.RankThree.CentralLiftSO.Lift

namespace CFSG.RankThree.CentralLiftSO.Lift
open Matrix
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
variable {k : Type} [Field k]

public theorem vSL_add (a b : k) : vSL (a + b) = vSL a * vSL b := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun x y => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_vSL, coe_vSL, coe_vSL]
  fin_cases x <;> fin_cases y <;> simp

end CFSG.RankThree.CentralLiftSO.Lift

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.G2D4Models.uSL_mul_uSL_tt (a b : K) : (uSL a : SL2 K) * uSL b = uSL (a + b) := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.ClassicalInvolution.ModelFacts.E7Model
open CFSG.LieType.Chevalley

public theorem uSL_inv_eq {F : Type} [Field F] (z : F) : (uSL z : SL2 F)⁻¹ = uSL (-z) := by
  rw [inv_eq_iff_mul_eq_one]
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.ClassicalInvolution.ModelFacts.E7Model

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisTw
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F]

public theorem _root_.CFSG.RankThree.Automorphisms.HSL_one_eq_one : (HSL (1 : Fˣ) : SL2 F) = 1 := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_HSL]

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisTw

namespace CFSG.ClassicalInvolution.ModelFacts.E7Model
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public theorem HSL_neg_one_mul (g : SL2 F) : HSL (-1 : Fˣ) * g = g * HSL (-1 : Fˣ) := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.ClassicalInvolution.ModelFacts.E7Model

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG.LieType.Chevalley
open Matrix
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem excOth_map_WSL (σ : L →+* L) :
    Matrix.SpecialLinearGroup.map σ (WSL : SL2 L) = WSL := by
  apply Subtype.ext
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [WSL]

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding
open CFSG.LieType.Chevalley
variable {L : Type} [Field L]

public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.LeviE6.uSL_injective_E6 : Function.Injective (uSL : L → SL2 L) := fun x y h => by
  have := congrArg (fun A : SL2 L => (A : Matrix (Fin 2) (Fin 2) L) 0 1) h
  simpa [uSL] using this

end CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding

namespace CFSG.ClassicalInvolution.Balance.Bootstrap
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem neg_one_eq_HSL : (-1 : SL2 K) = HSL (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HSL]

end CFSG.ClassicalInvolution.Balance.Bootstrap

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec8.G2Syl
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem WSL_conj_HSL (a : Kˣ) : (WSL : SL2 K) * HSL a * WSL⁻¹ = HSL a⁻¹ := by
  have h1 : (WSL : SL2 K) * HSL a = HSL a⁻¹ * WSL := by
    apply SL2_ext <;> simp [coe_WSL, coe_HSL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, mul_assoc, mul_inv_cancel, mul_one]

end CFSG.GH74.GLS.Stage1.Thm3.Sec8.G2Syl

namespace CFSG.ComponentClassification.AS81.Sec2Aut
open Matrix
open CFSG.LieType.Chevalley
variable {F : Type} [Field F] [CharP F 2] [Finite F]

omit [CharP F 2] [Finite F] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S267.BadExc.map_vSL_ringEquiv (σ : F ≃+* F) (t : F) :
    SpecialLinearGroup.map σ.toRingHom (vSL t) =
      vSL (σ t) := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    coe_vSL, coe_vSL]
  fin_cases i <;> fin_cases j <;> simp

end CFSG.ComponentClassification.AS81.Sec2Aut

namespace CFSG.RankThree.PartOne.KA5L
open Matrix
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

end CFSG.RankThree.PartOne.KA5L

namespace CFSG.LieType.SeitzGeneration.ExcHigh
open CFSG
open CFSG.LieType
open CFSG.LieType.Chevalley
variable (L : Type) [Field L]

public theorem sq_eq_one_of_mem_center_SL2 {z : SL2 L} (hz : z ∈ Subgroup.center (SL2 L)) :
    z ^ 2 = 1 := by
  obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  rw [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hrz, ← map_pow, hr, map_one,
    Matrix.SpecialLinearGroup.coe_one]

end CFSG.LieType.SeitzGeneration.ExcHigh

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding
open CFSG.LieType.Chevalley
variable {L : Type} [Field L]

public theorem WSL_eq_vuv : (WSL : SL2 L) = vSL (-1) * uSL 1 * vSL (-1) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WSL, uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.HardMathSupport.Seitz.G2Anisotropic.UnitaryEmbedding

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.LieType.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem WSL_mul_uSL (c : L) : (WSL : SL2 L) * uSL c = vSL (-c) * WSL := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_WSL, coe_uSL, coe_vSL]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CFSG.RankThree.PartOne.KLR
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type*} [Field K]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.LieComp.CompsPTwoDDatum.map_uSL' {K' : Type*} [Field K'] (f : K →+* K') (c : K) :
    Matrix.SpecialLinearGroup.map f (uSL c) = uSL (f c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_uSL]

end CFSG.RankThree.PartOne.KLR

namespace CFSG.RankThree.PartOne.KLR
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type*} [Field K]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.LieComp.CompsPTwoDDatum.map_vSL' {K' : Type*} [Field K'] (f : K →+* K') (c : K) :
    Matrix.SpecialLinearGroup.map f (vSL c) = vSL (f c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_vSL]

end CFSG.RankThree.PartOne.KLR

namespace CFSG.ComponentClassification.HarrisLit.L33.E1
open CFSG
open CFSG.LieType.Chevalley
variable {L : Type*} [Field L]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.uSL_mul_uSL_eq (a b : L) : uSL a * uSL b = uSL (a + b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uSL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

end CFSG.ComponentClassification.HarrisLit.L33.E1

namespace CFSG.LieType.Chevalley
variable {F : Type*} [Field F]

public theorem uSL_zero_eq_one : uSL (0 : F) = 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [coe_uSL]

end CFSG.LieType.Chevalley

namespace CFSG.RankThree.Automorphisms
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.SeitzReduction.TwistedE6Pilot.HSL_mul_HSL_eq {F : Type*} [Field F] (t t' : Fˣ) : HSL t * HSL t' = HSL (t * t') := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [HSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end CFSG.RankThree.Automorphisms

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.RankThree.PartOne.KEXC.HSL_pow_eq {F : Type*} [Field F] (l : Fˣ) (n : ℕ) : (HSL l : SL2 F) ^ n = HSL (l ^ n) := by
  induction n with
  | zero =>
    refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [coe_HSL]
  | succ n ih =>
    rw [pow_succ, ih]
    refine SL2_ext ?_ ?_ ?_ ?_ <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, coe_HSL, Matrix.mul_apply, Fin.sum_univ_two,
        pow_succ, mul_comm]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.LieType.Chevalley.E6GraphLevi
open scoped commutatorElement Pointwise
variable {E : Type} [Field E]

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.CrossChar.sl2_map_vSL {k : Type} [Field k] (ι : k →+* E) (c : k) :
    Matrix.SpecialLinearGroup.map ι (vSL c) = vSL (ι c) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vSL]

end CFSG.LieType.Chevalley.E6GraphLevi

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem det_comm_vSL_uSL_sub_one (s t : K) :
    (((⁅vSL s, uSL t⁆ : SL2 K) : Matrix (Fin 2) (Fin 2) K) - 1).det = -(s * t) ^ 2 := by
  rw [coe_comm_vSL_uSL, Matrix.det_fin_two]
  simp [Matrix.sub_apply]
  ring

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux

namespace CFSG.LieType.Chevalley

public theorem HSL_one {F : Type} [Field F] : HSL (1 : Fˣ) = 1 :=
  Subtype.ext (by
    rw [coe_HSL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

end CFSG.LieType.Chevalley

namespace CFSG.RankThree.CentralLiftSO.Sp
open Matrix
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
variable {k : Type} [Field k]

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.I1431.excOth_vSL_inv (t : k) : (vSL t)⁻¹ = vSL (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← Lift.vSL_add, add_neg_cancel, Lift.vSL_zero])

end CFSG.RankThree.CentralLiftSO.Sp

namespace CFSG.ComponentClassification.AS81.Sec2Aut
open Matrix
open CFSG.LieType.Chevalley
variable {F : Type} [Field F] [CharP F 2] [Finite F]

omit [CharP F 2] [Finite F] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S267.BadExc.map_uSL_ringEquiv (σ : F ≃+* F) (t : F) :
    SpecialLinearGroup.map σ.toRingHom (uSL t) =
      uSL (σ t) := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    coe_uSL, coe_uSL]
  fin_cases i <;> fin_cases j <;> simp

end CFSG.ComponentClassification.AS81.Sec2Aut

namespace CFSG.LieType.SeitzGeneration.ExcHighThree.TwE6Two
open CFSG.LieType.Chevalley

public theorem vSL_eq_conj {L : Type} [Field L] (c : L) : vSL c = WSL * uSL (-c) * WSL⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  change !![1, 0; c, 1] = !![0, 1; -1, 0] * !![1, -c; 0, 1] * Matrix.adjugate !![0, 1; -1, 0]
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.LieType.SeitzGeneration.ExcHighThree.TwE6Two

namespace CFSG.ComponentClassification.HarrisLit.L33.E1
open CFSG
open CFSG.LieType.Chevalley
variable {L : Type*} [Field L]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T263.DX.uSL_pow_nat (s : L) (n : ℕ) : uSL s ^ n = uSL ((n : L) * s) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, LieType.Chevalley.uSL_zero_eq_one]
  | succ n ih =>
    rw [pow_succ, ih, LocalAnalysis.WeakClosure81.uSL_mul_uSL_eq]
    congr 1
    push_cast
    ring

end CFSG.ComponentClassification.HarrisLit.L33.E1

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.LieType.Chevalley

public theorem orderOf_HSL {F : Type*} [Field F] (l : Fˣ) : orderOf (HSL l : SL2 F) = orderOf l := by
  refine orderOf_eq_orderOf_iff.2 fun n => ?_
  rw [RankThree.PartOne.KEXC.HSL_pow_eq]
  constructor
  · intro h
    have h00 := congrArg (fun g : SL2 F => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
    simp only [coe_HSL, Matrix.SpecialLinearGroup.coe_one] at h00
    exact Units.ext (by simpa using h00)
  · intro h
    rw [h]
    refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [coe_HSL]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.ComponentClassification.HarrisLit.L33.SR.E2
open CFSG
open CFSG.LieType.Chevalley

public theorem uSL_mul_vSL_pow_three {F : Type*} [Field F] [CharP F 2] :
    ((uSL 1 : SL2 F) * vSL 1) ^ 3 = 1 := by
  have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_one]
  change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F) ^ 3 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h2]

end CFSG.ComponentClassification.HarrisLit.L33.SR.E2

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8Two
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem uSL_mul_vSL_pow_three {K : Type} [Field K] [CharP K 2] :
    ((uSL (1 : K) * vSL 1 : SL2 K)) ^ 3 = 1 := by
  have hg : (((uSL (1 : K) * vSL 1 : SL2 K)) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two, CharTwo.two_eq_zero]
  refine Subtype.ext ?_
  rw [pow_succ, pow_succ, pow_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two, CharTwo.two_eq_zero]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8Two

namespace CFSG.ComponentClassification.ExcSelector
open CFSG
open CFSG.LieType.Chevalley
variable {F : Type} [Field F]

public theorem uSL_pow (c : F) (n : ℕ) : uSL c ^ n = uSL ((n : F) * c) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_uSL]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_uSL, Matrix.mul_apply, Fin.sum_univ_two]
    ring

end CFSG.ComponentClassification.ExcSelector

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.Parrott.D4Graph
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem sq_eq_one_of_mem_center {A : SL2 K} (hA : A ∈ Subgroup.center (SL2 K)) : A * A = 1 := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have hr2 : r * r = 1 := by simpa [sq] using hr
  ext i j
  have e : ((A * A : SL2 K) : Matrix (Fin 2) (Fin 2) K) = Matrix.scalar (Fin 2) (r * r) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← hrA, ← map_mul]
  rw [e, hr2, map_one]
  rfl

end CFSG.LieType.SeitzGeneration.ExcWideThree.Parrott.D4Graph

namespace CFSG.LieType.Chevalley
open Matrix
variable {L : Type} {K : Type} [Field L] [Field K] (f : L →+* K)

public theorem map_uSL (s : L) : SpecialLinearGroup.map f (uSL s) = uSL (f s) :=
  SL2_ext (by simp [coe_uSL]) (by simp [coe_uSL]) (by simp [coe_uSL]) (by simp [coe_uSL])

end CFSG.LieType.Chevalley

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

public theorem HSL_pow_three {t : Kˣ} (ht : t ^ 3 = 1) : (HSL t : SL2 K) ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  have h : (t : K) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]
  have h' : ((t⁻¹ : Kˣ) : K) = (t : K) ^ 2 := by
    have : (t⁻¹ : Kˣ) = t ^ 2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', ht]
    rw [this, Units.val_pow_eq_pow_val]
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, Matrix.mul_apply, Fin.sum_univ_two, h'] <;>
    first | linear_combination h | linear_combination ((t : K) ^ 3 + 1) * h

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.RankThree.CentralLiftSO.Lift
open Matrix
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
variable {k : Type} [Field k]

public theorem vSL_pow (t : k) (n : ℕ) : vSL t ^ n = vSL ((n : k) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, vSL_zero]
  | succ n ih => rw [pow_succ, ih, ← vSL_add, Nat.cast_succ, add_mul, one_mul]

end CFSG.RankThree.CentralLiftSO.Lift

namespace CFSG.LieType.Chevalley.E6GraphLevi
open scoped commutatorElement Pointwise
variable {E : Type} [Field E]

public theorem map_uSL {k : Type} [Field k] (ι : k →+* E) (c : k) :
    Matrix.SpecialLinearGroup.map ι (uSL c) = uSL (ι c) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uSL]

end CFSG.LieType.Chevalley.E6GraphLevi
