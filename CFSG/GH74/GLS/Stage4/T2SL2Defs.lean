module

public import CFSG.GH74.GLS.Stage4.HexSL2Defs

public noncomputable section

namespace CFSG.GH74.GLS.Stage4.Rest.T2

open CFSG.GH74.GLS.Stage4.Hex

variable {F : Type} [Field F]

@[expose] def negOne (F : Type) [Field F] : SL2 F := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

@[simp] theorem coe_negOne : (negOne F : Matrix (Fin 2) (Fin 2) F) = !![-1, 0; 0, -1] := rfl

@[expose] def slConj (g : GL (Fin 2) F) : SL2 F →* SL2 F where
  toFun x := ⟨(g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F) *
    ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), by
      have h1 : (g : Matrix (Fin 2) (Fin 2) F).det * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det
          = 1 := by
        rw [← Matrix.det_mul]
        simp
      rw [Matrix.det_mul, Matrix.det_mul, x.2, mul_one, h1]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    have h : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) = 1 := by
      simp
    show (g : Matrix (Fin 2) (Fin 2) F) * ((x * y : SL2 F) : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ((g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
      ((g : Matrix (Fin 2) (Fin 2) F) * (y : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))
    rw [Matrix.SpecialLinearGroup.coe_mul]
    have h2 : ((g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
      ((g : Matrix (Fin 2) (Fin 2) F) * (y : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      (g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F) *
        (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F)) *
        (y : Matrix (Fin 2) (Fin 2) F) * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      simp only [Matrix.mul_assoc]
    rw [h2, h, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

theorem coe_slConj (g : GL (Fin 2) F) (x : SL2 F) :
    (slConj g x : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F) *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := rfl

@[expose] def diagGL (a b : Fˣ) : GL (Fin 2) F :=
  ⟨!![(a : F), 0; 0, (b : F)], !![((a⁻¹ : Fˣ) : F), 0; 0, ((b⁻¹ : Fˣ) : F)], by
    ext i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

@[simp] theorem coe_diagGL (a b : Fˣ) :
    (diagGL a b : GL (Fin 2) F) = (!![(a : F), 0; 0, (b : F)] : Matrix (Fin 2) (Fin 2) F) := rfl

@[expose] def dNeg (F : Type) [Field F] : GL (Fin 2) F := diagGL 1 (-1)

@[expose] def uSub (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧ (x : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
    (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  mul_mem' := by
    rintro x y ⟨hx00, hx11, hx10⟩ ⟨hy00, hy11, hy10⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx00, hx11, hx10,
      hy00, hy11, hy10]
  one_mem' := by simp
  inv_mem' := by
    rintro x ⟨hx00, hx11, hx10⟩
    have h := x.2
    rw [Matrix.det_fin_two, hx00, hx11, hx10] at h
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx00, hx11, hx10]

@[expose] def lSub (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧ (x : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
    (x : Matrix (Fin 2) (Fin 2) F) 0 1 = 0}
  mul_mem' := by
    rintro x y ⟨hx00, hx11, hx01⟩ ⟨hy00, hy11, hy01⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx00, hx11, hx01,
      hy00, hy11, hy01]
  one_mem' := by simp
  inv_mem' := by
    rintro x ⟨hx00, hx11, hx01⟩
    have h := x.2
    rw [Matrix.det_fin_two, hx00, hx11, hx01] at h
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx00, hx11, hx01]

@[expose] def tSub (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  mul_mem' := by
    rintro x y ⟨hx01, hx10⟩ ⟨hy01, hy10⟩
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx01, hx10, hy01,
      hy10]
  one_mem' := by simp
  inv_mem' := by
    rintro x ⟨hx01, hx10⟩
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx01, hx10]

end CFSG.GH74.GLS.Stage4.Rest.T2

end

namespace CFSG.GH74.GLS.Stage4.Rest
open Subgroup
open CFSG.GH74.GLS.Stage4.Hex
open CFSG.GH74.GLS.Stage4.Rest.T2
open scoped TensorProduct
variable {F : Type} [Field F]

public theorem sl2U_mem_uSub (c : F) : sl2U c ∈ uSub F := by
  simp [uSub]

end CFSG.GH74.GLS.Stage4.Rest

namespace CFSG.GH74.GLS.Stage4.Rest.T6
open CFSG.GH74.GLS.Stage4.Hex
open CFSG.GH74.GLS.Stage4.Rest.T2
open scoped commutatorElement

public theorem t6_cent_uSub {F : Type} [Field F] (g : SL2 F) (hg : ∀ c : F, g * sl2U c = sl2U c * g) :
    ∃ s : F, g = sl2U s ∨ g = negOne F * sl2U s := by
  obtain ⟨a, b, c, d, hgm⟩ : ∃ a b c d : F, (g : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] :=
    ⟨g 0 0, g 0 1, g 1 0, g 1 1, Matrix.eta_fin_two _⟩
  have h := hg 1
  have e00 := congrArg (fun x : SL2 F => (x : Matrix (Fin 2) (Fin 2) F) 0 0) h
  have e01 := congrArg (fun x : SL2 F => (x : Matrix (Fin 2) (Fin 2) F) 0 1) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hgm] at e00 e01
  simp [sl2U] at e00 e01
  have hdet := g.2
  rw [Matrix.det_fin_two, hgm] at hdet
  simp at hdet
  have hc : c = 0 := e00
  have hd : d = a := by linear_combination -e01
  subst hc hd
  have ha : (d - 1) * (d + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.1 ha with h1 | h1
  · refine ⟨b, Or.inl ?_⟩
    have : d = 1 := by linear_combination h1
    subst this
    apply Subtype.ext
    rw [hgm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2U]
  · refine ⟨-b, Or.inr ?_⟩
    have : d = -1 := by linear_combination h1
    subst this
    apply Subtype.ext
    rw [hgm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [sl2U, negOne]

end CFSG.GH74.GLS.Stage4.Rest.T6

namespace CFSG.GH74.GLS.Stage4.Rest.T6
open Subgroup
open CFSG.GH74.GLS.Stage4.Hex
open CFSG.GH74.GLS.Stage4.Rest.T2
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem t6_coord_equiv {F : Type} [Field F] {φ : SL2 F →* G} (hinj : Function.Injective φ) {K : Subgroup G}
    (hrange : φ.range = K) {z : G} (hz : φ (negOne F) = z) (hzK : z ∈ K) :
    ∃ e : ↥K ≃* SL2 F, e ⟨z, hzK⟩ = negOne F := by
  refine ⟨(MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hinj).symm, ?_⟩
  show (MonoidHom.ofInjective hinj).symm (MulEquiv.subgroupCongr hrange.symm ⟨z, hzK⟩) = negOne F
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext
  show z = φ (negOne F)
  rw [hz]

end CFSG.GH74.GLS.Stage4.Rest.T6
