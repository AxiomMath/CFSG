module

public import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Quasithin.EmptyFaithful.S153E59C
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank

namespace S153E58

open Matrix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

abbrev V3 : Type := Multiplicative (Fin 3 → ZMod 2)

section Transvections

theorem transv_sq : ∀ x φ : Fin 3 → ZMod 2, φ ⬝ᵥ x = 0 →
    ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + vecMulVec x φ) *
      ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + vecMulVec x φ) = 1 := by
  decide

@[expose] def transvGL (x φ : Fin 3 → ZMod 2) (h : φ ⬝ᵥ x = 0) : GL (Fin 3) (ZMod 2) :=
  ⟨1 + vecMulVec x φ, 1 + vecMulVec x φ, transv_sq x φ h, transv_sq x φ h⟩

theorem transvGL_mulVec (x φ : Fin 3 → ZMod 2) (h : φ ⬝ᵥ x = 0) (v : Fin 3 → ZMod 2) :
    ((transvGL x φ h : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v =
      v + (φ ⬝ᵥ v) • x := by
  change ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + vecMulVec x φ) *ᵥ v = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp

theorem key_form : ∀ v x : Fin 3 → ZMod 2, x ≠ 0 →
    ∃ φ w : Fin 3 → ZMod 2, φ ⬝ᵥ x = 0 ∧ φ ⬝ᵥ v = 0 ∧ φ ⬝ᵥ w = 1 := by
  decide

theorem key_schur : ∀ x : Fin 3 → ZMod 2, x ≠ 0 →
    ∃ φ v : Fin 3 → ZMod 2, φ ⬝ᵥ x = 0 ∧ φ ⬝ᵥ v = 1 := by
  decide

@[expose] def transvSL (x φ : Fin 3 → ZMod 2) (h : φ ⬝ᵥ x = 0) : ↥(StatedSL 3 (ZMod 2)) :=
  ⟨transvGL x φ h, mem_statedSL_three_two _⟩

end Transvections

section AutGL

@[expose] noncomputable def mulAutPiEquivLinearEquiv (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 2)) ≃*
      ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) where
  toFun φ :=
    { ((AddEquiv.toMultiplicative.symm φ :
          (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).toAddMonoidHom.toZModLinearMap 2) with
      invFun := (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).symm
      left_inv :=
        (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).left_inv
      right_inv :=
        (AddEquiv.toMultiplicative.symm φ : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)).right_inv }
  invFun ψ := AddEquiv.toMultiplicative ψ.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[expose] noncomputable def mulAutPiEquivGL (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 2)) ≃* GL (Fin d) (ZMod 2) :=
  (mulAutPiEquivLinearEquiv d).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin d → ZMod 2)).symm.trans
      (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod 2)).symm)

theorem mulAutPiEquivGL_symm_apply (d : ℕ) (γ : GL (Fin d) (ZMod 2))
    (x : Multiplicative (Fin d → ZMod 2)) :
    (mulAutPiEquivGL d).symm γ x =
      Multiplicative.ofAdd ((γ : Matrix (Fin d) (Fin d) (ZMod 2)).mulVec
        (Multiplicative.toAdd x)) := by
  simp [mulAutPiEquivGL, mulAutPiEquivLinearEquiv, LinearMap.GeneralLinearGroup.generalLinearEquiv]

theorem isSimpleGroup_statedSL_three_two : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) :=
  CFSG.Quasithin.S153E59.isSimpleGroup_statedSL_three_two

end AutGL

end S153E58

end CFSG.Quasithin
