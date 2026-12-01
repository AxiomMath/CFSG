module

public import CFSG.Sporadic.Schreier.LySevenProofBase
public import CFSG.Sporadic.Ly.OmegaSpace
public import CFSG.Sporadic.Ly.OmegaTheory

public noncomputable section

namespace CFSG.Sporadic.Ly.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.LySchreier.Native Matrix MulAction

@[ext] structure LySp where
  V : Submodule (ZMod 5) (Fin 111 → ZMod 5)

instance lySpAct (hseed : LySeed) : MulAction (J hseed) LySp where
  smul g W := ⟨W.V.map (Matrix.mulVecLin (mat hseed g))⟩
  one_smul W := by
    ext1
    change W.V.map (Matrix.mulVecLin (mat hseed 1)) = W.V
    rw [mat_one hseed, Matrix.mulVecLin_one, Submodule.map_id]
  mul_smul g h W := by
    ext1
    change W.V.map (Matrix.mulVecLin (mat hseed (g * h))) =
      (W.V.map (Matrix.mulVecLin (mat hseed h))).map (Matrix.mulVecLin (mat hseed g))
    rw [← Submodule.map_comp, mat_mul hseed, Matrix.mulVecLin_mul]

theorem lySp_smul_V (hseed : LySeed) (g : J hseed) (W : LySp) :
    (g • W).V = W.V.map (Matrix.mulVecLin (mat hseed g)) := rfl

theorem mat_inv_mul (hseed : LySeed) (g : J hseed) :
    mat hseed g⁻¹ * mat hseed g = 1 := by
  rw [← mat_mul hseed, inv_mul_cancel, mat_one hseed]

theorem mat_mul_inv (hseed : LySeed) (g : J hseed) :
    mat hseed g * mat hseed g⁻¹ = 1 := by
  rw [← mat_mul hseed, mul_inv_cancel, mat_one hseed]

theorem mat_inv_eq (hseed : LySeed) (g : J hseed) : mat hseed g⁻¹ = (mat hseed g)⁻¹ :=
  (Matrix.inv_eq_right_inv (mat_mul_inv hseed g)).symm

@[expose] def imOp (E : LyOperator) : LySp := ⟨LinearMap.range (Matrix.mulVecLin E.val)⟩

theorem imOp_smul (hseed : LySeed) (g : J hseed) (E : LyOperator) :
    imOp (g • E) = g • imOp E := by
  ext1
  change LinearMap.range (Matrix.mulVecLin (mat hseed g * E.val * mat hseed g⁻¹)) =
    (LinearMap.range (Matrix.mulVecLin E.val)).map (Matrix.mulVecLin (mat hseed g))
  have hs : LinearMap.range (Matrix.mulVecLin (mat hseed g⁻¹)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨mat hseed g *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mat_inv_mul hseed, Matrix.one_mulVec]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hs, Matrix.mulVecLin_mul,
    LinearMap.range_comp]

theorem range_eq_rs (M : Matrix (Fin 111) (Fin 7) (ZMod 5)) :
    LinearMap.range (Matrix.mulVecLin M) = rs Mᵀ := by
  rw [Matrix.range_mulVecLin]
  rfl

@[ext] structure Form7 where
  M : Matrix (Fin 7) (Fin 7) (ZMod 5)

theorem restr7_mulH
    (hseed : LySeed) (g h : lyH hseed) :
    restr7 hseed ((g * h : lyH hseed) : J hseed) =
      restr7 hseed (g : J hseed) * restr7 hseed (h : J hseed) :=
  restr7_of_eq hseed (stabU_mul hseed (lyH_le_stabU hseed g.2) (lyH_le_stabU hseed h.2))

instance form7Act
    (hseed : LySeed) : MulAction (lyH hseed) Form7 where
  smul h X := ⟨(restr7 hseed ((h⁻¹ : lyH hseed) : J hseed))ᵀ * X.M *
    restr7 hseed ((h⁻¹ : lyH hseed) : J hseed)⟩
  one_smul X := by
    ext1
    change (restr7 hseed ((1⁻¹ : lyH hseed) : J hseed))ᵀ * X.M *
      restr7 hseed ((1⁻¹ : lyH hseed) : J hseed) = X.M
    rw [inv_one, Subgroup.coe_one, restr7_one hseed, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  mul_smul g h X := by
    ext1
    change (restr7 hseed (((g * h)⁻¹ : lyH hseed) : J hseed))ᵀ * X.M *
        restr7 hseed (((g * h)⁻¹ : lyH hseed) : J hseed) =
      (restr7 hseed ((g⁻¹ : lyH hseed) : J hseed))ᵀ *
        ((restr7 hseed ((h⁻¹ : lyH hseed) : J hseed))ᵀ * X.M *
          restr7 hseed ((h⁻¹ : lyH hseed) : J hseed)) *
        restr7 hseed ((g⁻¹ : lyH hseed) : J hseed)
    rw [_root_.mul_inv_rev, restr7_mulH hseed, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem form7_smul_M
    (hseed : LySeed) (h : lyH hseed) (X : Form7) :
    (h • X).M = (restr7 hseed ((h⁻¹ : lyH hseed) : J hseed))ᵀ * X.M *
      restr7 hseed ((h⁻¹ : lyH hseed) : J hseed) := rfl

@[expose] def beta (E : LyOperator) : Form7 := ⟨lyUᵀ * E.valᵀ * lyF * lyU⟩

theorem lyF_form (hseed : LySeed) (g : J hseed) :
    (mat hseed g)ᵀ * lyF * mat hseed g = lyF := by
  exact (det_and_form hseed g).2

theorem restr7_inv'
    (hseed : LySeed) (h : lyH hseed) :
    restr7 hseed ((h⁻¹ : lyH hseed) : J hseed) = (restr7 hseed (h : J hseed))⁻¹ := by
  have e : restr7 hseed (h : J hseed) * restr7 hseed ((h⁻¹ : lyH hseed) : J hseed) = 1 := by
    rw [← restr7_mulH hseed, mul_inv_cancel, Subgroup.coe_one, restr7_one hseed]
  exact (Matrix.inv_eq_right_inv e).symm

theorem beta_smul
    (hseed : LySeed) (h : lyH hseed) (E : LyOperator) :
    beta ((h : J hseed) • E) = h • beta E := by
  ext1
  change lyUᵀ * (mat hseed (h : J hseed) * E.val * mat hseed (h : J hseed)⁻¹)ᵀ *
      lyF * lyU =
    (restr7 hseed ((h⁻¹ : lyH hseed) : J hseed))ᵀ *
      (lyUᵀ * E.valᵀ * lyF * lyU) * restr7 hseed ((h⁻¹ : lyH hseed) : J hseed)
  have hdet : IsUnit (mat hseed (h : J hseed)).det := by
    rw [(det_and_form hseed (h : J hseed)).1]
    exact isUnit_one
  have hr : IsUnit (restr7 hseed (h : J hseed)).det := by
    have e : restr7 hseed (h : J hseed) *
        restr7 hseed ((h⁻¹ : lyH hseed) : J hseed) = 1 := by
      rw [← restr7_mulH hseed, mul_inv_cancel, Subgroup.coe_one, restr7_one hseed]
    exact Matrix.isUnit_det_of_right_inverse e
  rw [mat_inv_eq hseed, restr7_inv' hseed h]
  exact beta_conj lyF (mat hseed (h : J hseed)) E.val lyU (restr7 hseed (h : J hseed))
    (lyF_form hseed _) (lyH_le_stabU hseed h.2) hdet hr

theorem lyE_eq : lyE = keyT bpRootKey * lyF := by
  rw [keyT_bpRoot]
  rfl

theorem aStar_fix_opE
    (hseed : LySeed) {j : ℕ} (h2 : 2 ≤ j) (h7 : j < 7) :
    aStar hseed j • opE = opE := by
  have hk := (sevenFacts.gens j h2 h7).1
  have e := keyT_actKey (pairAt asArr j).1 bpRoot_canon.1 hk
  rw [(repM_asArr hseed j).1] at e
  ext1
  rw [LyOperator.smul_val hseed]
  change mat hseed (aStar hseed j) * lyE * mat hseed (aStar hseed j)⁻¹ = lyE
  rw [lyE_eq, conj_tensor hseed, ← e]

theorem lyH_le_stab
    (hseed : LySeed) : lyH hseed ≤ stabilizer (J hseed) opE := by
  rw [lyH, Subgroup.closure_le]
  rintro _ ⟨j, ⟨h2, h6⟩, rfl⟩
  exact aStar_fix_opE hseed h2 (by omega)

instance lyOperator_finite : Finite LyOperator :=
  Finite.of_injective LyOperator.val fun _ _ h => LyOperator.ext h

instance lySp_finite : Finite LySp :=
  Finite.of_injective LySp.V fun _ _ h => LySp.ext h

instance form7_finite : Finite Form7 :=
  Finite.of_injective Form7.M fun _ _ h => Form7.ext h

end CFSG.Sporadic.Ly.Omega

end
