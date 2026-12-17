module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearFlag

open Matrix Module Subgroup CFSG.ComponentClassification

variable {K : Type*} [Field K] {n : ℕ}

@[expose] def coordImage (σ : K ≃+* K) (W : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) where
  carrier := {v | (fun i => σ.symm (v i)) ∈ W}
  add_mem' {v w} hv hw := by
    change (fun i => σ.symm ((v + w) i)) ∈ W
    convert W.add_mem hv hw using 1
    ext i
    simp
  zero_mem' := by
    change (fun i => σ.symm ((0 : Fin n → K) i)) ∈ W
    convert W.zero_mem using 1
    ext i
    simp
  smul_mem' c v hv := by
    change (fun i => σ.symm ((c • v) i)) ∈ W
    convert W.smul_mem (σ.symm c) hv using 1
    ext i
    simp

theorem mem_coordImage {σ : K ≃+* K} {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ coordImage σ W ↔ (fun i => σ.symm (v i)) ∈ W :=
  Iff.rfl

theorem coord_mem_coordImage {σ : K ≃+* K} {W : Submodule K (Fin n → K)} {w : Fin n → K}
    (hw : w ∈ W) : (fun i => σ (w i)) ∈ coordImage σ W := by
  rw [mem_coordImage]
  simpa using hw

theorem coordImage_injective (σ : K ≃+* K) :
    Function.Injective (coordImage (n := n) σ) := by
  intro W₁ W₂ h
  ext w
  constructor
  · intro hw
    have := coord_mem_coordImage (σ := σ) hw
    rw [h, mem_coordImage] at this
    simpa using this
  · intro hw
    have := coord_mem_coordImage (σ := σ) hw
    rw [← h, mem_coordImage] at this
    simpa using this

theorem coordImage_map (σ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) :
    coordImage σ (W.map (mulVecLin M)) =
      (coordImage σ W).map (mulVecLin (M.map σ)) := by
  ext v
  rw [mem_coordImage, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hwv⟩
    refine ⟨fun i => σ (w i), coord_mem_coordImage hw, ?_⟩
    ext i
    have h := RingHom.map_mulVec σ.toRingHom M w i
    have hw' : (M *ᵥ w) i = σ.symm (v i) := congrFun hwv i
    rw [hw'] at h
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
      RingEquiv.apply_symm_apply] at h
    rw [mulVecLin_apply]
    exact h.symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => σ.symm (u i), mem_coordImage.mp hu, ?_⟩
    ext i
    rw [mulVecLin_apply, mulVecLin_apply]
    have h := RingHom.map_mulVec σ.symm.toRingHom (M.map σ) u i
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def] at h
    rw [h]
    congr 2
    ext a b
    simp

@[expose] def dotOrth (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  (1 : Matrix (Fin n) (Fin n) K).toBilin'.orthogonal W

theorem mem_dotOrth {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ dotOrth W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0 := by
  rw [dotOrth, LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun w _ => ?_
  rw [toBilin'_apply', one_mulVec, dotProduct_comm]

theorem dotForm_nondegenerate :
    (1 : Matrix (Fin n) (Fin n) K).toBilin'.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    (by rw [det_one]; exact one_ne_zero)

theorem dotForm_isRefl : (1 : Matrix (Fin n) (Fin n) K).toBilin'.IsRefl := by
  intro v w h
  rw [toBilin'_apply', one_mulVec] at h ⊢
  rw [dotProduct_comm]
  exact h

theorem finrank_dotOrth (W : Submodule K (Fin n → K)) :
    finrank K (dotOrth W) = n - finrank K W := by
  rw [dotOrth, LinearMap.BilinForm.finrank_orthogonal dotForm_nondegenerate, finrank_fin_fun]

theorem dotOrth_dotOrth (W : Submodule K (Fin n → K)) : dotOrth (dotOrth W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate dotForm_isRefl W

theorem dotOrth_injective : Function.Injective (dotOrth (K := K) (n := n)) := fun W₁ W₂ h => by
  rw [← dotOrth_dotOrth W₁, h, dotOrth_dotOrth]

theorem map_dotOrth (g : SpecialLinearGroup (Fin n) K) (W : Submodule K (Fin n → K)) :
    (dotOrth W).map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) =
      dotOrth (W.map (mulVecLin ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ)) := by
  have hinv : (g : Matrix (Fin n) (Fin n) K)ᵀ *
      ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    have h : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (g : Matrix (Fin n) (Fin n) K) = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [← transpose_mul, h, transpose_one]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_dotOrth] at hv
    rw [mem_dotOrth]
    rintro _ ⟨w, hw, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, hinv, one_mulVec, dotProduct_comm]
    exact hv w hw
  · have h1 : finrank K ((dotOrth W).map (mulVecLin (g : Matrix (Fin n) (Fin n) K))) =
        finrank K (dotOrth W) := LinearEquiv.finrank_map_eq (SpecialLinearGroup.toLin' g) _
    have h2 : finrank K (W.map (mulVecLin ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ)) = finrank K W :=
      LinearEquiv.finrank_map_eq
        (SpecialLinearGroup.toLin' (CatalogueBGraphForm.slGraphAut n K g)) W
    rw [h1, finrank_dotOrth, finrank_dotOrth, h2]

theorem map_mulVecLin_mul (M N : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) :
    W.map (mulVecLin (M * N)) = (W.map (mulVecLin N)).map (mulVecLin M) := by
  rw [mulVecLin_mul, Submodule.map_comp]

theorem map_stabilizer_slConjugation (A : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    (stabilizer W).map (CatalogueBHigherLinearAction.slConjugation n K A :
        SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K) =
      stabilizer (W.map (mulVecLin (A : Matrix (Fin n) (Fin n) K))) := by
  have hAA : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) =
      1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hAA' : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, mem_stabilizer, mem_stabilizer]
  change W.map (mulVecLin ((CatalogueBHigherLinearAction.slConjugation n K A)⁻¹ g :
    SpecialLinearGroup (Fin n) K)) = W ↔ _
  rw [← map_inv, coe_slConjugation, inv_inv, map_mulVecLin_mul, map_mulVecLin_mul]
  have hinvmap : ∀ X : Submodule K (Fin n → K),
      (X.map (mulVecLin ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))).map
        (mulVecLin (A : Matrix (Fin n) (Fin n) K)) = X := fun X => by
    rw [← Submodule.map_comp, ← mulVecLin_mul, hAA', mulVecLin_one, Submodule.map_id]
  have hmapinv : ∀ X : Submodule K (Fin n → K),
      (X.map (mulVecLin (A : Matrix (Fin n) (Fin n) K))).map
        (mulVecLin ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) = X := fun X => by
    rw [← Submodule.map_comp, ← mulVecLin_mul, hAA, mulVecLin_one, Submodule.map_id]
  constructor
  · intro h
    rw [← hinvmap ((W.map (mulVecLin (A : Matrix (Fin n) (Fin n) K))).map
      (mulVecLin (g : Matrix (Fin n) (Fin n) K))), h]
  · intro h
    rw [h, hmapinv]

theorem map_stabilizer_slFieldAut (σ : K ≃+* K) (W : Submodule K (Fin n → K)) :
    (stabilizer W).map (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ :
        SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K) =
      stabilizer (coordImage σ W) := by
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, mem_stabilizer, mem_stabilizer]
  change W.map (mulVecLin ((CatalogueBHigherLinearField.slFieldAut (Fin n) K σ)⁻¹ g :
    SpecialLinearGroup (Fin n) K)) = W ↔ _
  rw [← map_inv, ← (coordImage_injective σ).eq_iff, coordImage_map]
  have hmat : (((CatalogueBHigherLinearField.slFieldAut (Fin n) K σ⁻¹) g :
      SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ =
      (g : Matrix (Fin n) (Fin n) K) := by
    ext i j
    change σ (σ.symm _) = _
    exact σ.apply_symm_apply _
  rw [hmat]

theorem map_stabilizer_slGraphAut (W : Submodule K (Fin n → K)) :
    (stabilizer W).map (CatalogueBGraphForm.slGraphAut n K :
        SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K) =
      stabilizer (dotOrth W) := by
  have hinv : (CatalogueBGraphForm.slGraphAut n K).symm = CatalogueBGraphForm.slGraphAut n K := by
    have h := CatalogueBGraphForm.slGraphAut_sq n K
    rw [pow_two] at h
    exact (eq_inv_of_mul_eq_one_left h).symm
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm, hinv, Subgroup.mem_comap, mem_stabilizer, mem_stabilizer]
  rw [map_dotOrth, dotOrth_injective.eq_iff]
  rfl

theorem map_projStabilizer_descendAut (e : MulAut (SpecialLinearGroup (Fin n) K))
    (W : Submodule K (Fin n → K)) :
    (projStabilizer W).map (descendAut n K e : projectiveSL n K →* projectiveSL n K) =
      ((stabilizer W).map (e : SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K)).map
        (proj n K) := by
  rw [projStabilizer, Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem slField_mul_slConjugation_mul_inv (σ : K ≃+* K) (A : GL (Fin n) K) :
    CatalogueBHigherLinearField.slFieldAut (Fin n) K σ *
        CatalogueBHigherLinearAction.slConjugation n K A *
        (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ)⁻¹ =
      CatalogueBHigherLinearAction.slConjugation n K
        (CatalogueBHigherLinearField.glFieldEquiv (Fin n) σ A) := by
  rw [← map_inv]
  ext g : 1
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (CatalogueBHigherLinearField.slFieldEquiv (Fin n) σ
    (CatalogueBHigherLinearAction.slConjugation n K A
      (CatalogueBHigherLinearField.slFieldEquiv (Fin n) σ⁻¹ g))) = _
  rw [CatalogueBHigherLinearField.toGL_slFieldEquiv,
    CatalogueBHigherLinearAction.toGL_slConjugation, CatalogueBHigherLinearField.toGL_slFieldEquiv,
    CatalogueBHigherLinearAction.toGL_slConjugation, map_mul, map_mul, map_inv]
  congr 2
  ext i j
  change σ (σ.symm _) = _
  exact σ.apply_symm_apply _

theorem slGraph_mul_slGraph : CatalogueBGraphForm.slGraphAut n K *
    CatalogueBGraphForm.slGraphAut n K = 1 := by
  rw [← pow_two, CatalogueBGraphForm.slGraphAut_sq]

theorem slGraph_mul_slConjugation_mul_slGraph (A : GL (Fin n) K) :
    CatalogueBGraphForm.slGraphAut n K * CatalogueBHigherLinearAction.slConjugation n K A *
        CatalogueBGraphForm.slGraphAut n K =
      CatalogueBHigherLinearAction.slConjugation n K (GeneralLinearGroup.inverseTranspose A) := by
  ext g : 1
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (CatalogueBGraphForm.slGraphAut n K
    (CatalogueBHigherLinearAction.slConjugation n K A (CatalogueBGraphForm.slGraphAut n K g))) = _
  rw [CatalogueBGraphForm.toGL_slGraphAut, CatalogueBHigherLinearAction.toGL_slConjugation,
    CatalogueBGraphForm.toGL_slGraphAut, CatalogueBHigherLinearAction.toGL_slConjugation,
    map_mul, map_mul, map_inv]
  congr 2
  exact GeneralLinearGroup.inverseTranspose_inverseTranspose _

theorem glFieldEquiv_inverseTranspose (σ : K ≃+* K) (Y : GL (Fin n) K) :
    CatalogueBHigherLinearField.glFieldEquiv (Fin n) σ (GeneralLinearGroup.inverseTranspose Y) =
      GeneralLinearGroup.inverseTranspose
        (CatalogueBHigherLinearField.glFieldEquiv (Fin n) σ Y) := by
  ext i j
  rw [CatalogueBHigherLinearField.glFieldEquiv_entry, GeneralLinearGroup.coe_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, transpose_apply, transpose_apply, ← map_inv,
    CatalogueBHigherLinearField.glFieldEquiv_entry]

theorem slGraph_mul_slField_mul_slGraph (σ : K ≃+* K) :
    CatalogueBGraphForm.slGraphAut n K * CatalogueBHigherLinearField.slFieldAut (Fin n) K σ *
        CatalogueBGraphForm.slGraphAut n K =
      CatalogueBHigherLinearField.slFieldAut (Fin n) K σ := by
  ext g : 1
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (CatalogueBGraphForm.slGraphAut n K
    (CatalogueBHigherLinearField.slFieldEquiv (Fin n) σ (CatalogueBGraphForm.slGraphAut n K g))) =
    SpecialLinearGroup.toGL (CatalogueBHigherLinearField.slFieldEquiv (Fin n) σ g)
  rw [CatalogueBGraphForm.toGL_slGraphAut, CatalogueBHigherLinearField.toGL_slFieldEquiv,
    CatalogueBGraphForm.toGL_slGraphAut, CatalogueBHigherLinearField.toGL_slFieldEquiv]
  change GeneralLinearGroup.inverseTranspose (CatalogueBHigherLinearField.glFieldEquiv (Fin n) σ
    (GeneralLinearGroup.inverseTranspose (SpecialLinearGroup.toGL g))) = _
  rw [glFieldEquiv_inverseTranspose, GeneralLinearGroup.inverseTranspose_inverseTranspose]

theorem standard_automorphism_transport :
    (∀ A B : GL (Fin n) K, conjAut n K A * conjAut n K B = conjAut n K (A * B)) ∧
    (∀ σ τ : K ≃+* K, fieldAut n K σ * fieldAut n K τ = fieldAut n K (σ * τ)) ∧
    (∀ (σ : K ≃+* K) (A : GL (Fin n) K), fieldAut n K σ * conjAut n K A * (fieldAut n K σ)⁻¹ =
      conjAut n K (GeneralLinearGroup.map (σ : K →+* K) A)) ∧
    dualAut n K * dualAut n K = 1 ∧
    (∀ A : GL (Fin n) K, dualAut n K * conjAut n K A * dualAut n K =
      conjAut n K (GeneralLinearGroup.inverseTranspose A)) ∧
    (∀ σ : K ≃+* K, dualAut n K * fieldAut n K σ * dualAut n K = fieldAut n K σ) ∧
    (∀ (A : GL (Fin n) K) (W : Submodule K (Fin n → K)),
      (projStabilizer W).map (conjAut n K A : projectiveSL n K →* projectiveSL n K) =
        projStabilizer (W.map (mulVecLin (A : Matrix (Fin n) (Fin n) K)))) ∧
    (∀ (σ : K ≃+* K) (W : Submodule K (Fin n → K)),
      (projStabilizer W).map (fieldAut n K σ : projectiveSL n K →* projectiveSL n K) =
        projStabilizer (coordImage σ W)) ∧
    (∀ W : Submodule K (Fin n → K),
      (projStabilizer W).map (dualAut n K : projectiveSL n K →* projectiveSL n K) =
        projStabilizer (dotOrth W)) ∧
    (1 ≤ n →
      (fun L => (projStabilizer L).map (dualAut n K : projectiveSL n K →* projectiveSL n K)) ''
          {L : Submodule K (Fin n → K) | finrank K L = 1} =
        projStabilizer '' {H : Submodule K (Fin n → K) | finrank K H = n - 1} ∧
      (fun H => (projStabilizer H).map (dualAut n K : projectiveSL n K →* projectiveSL n K)) ''
          {H : Submodule K (Fin n → K) | finrank K H = n - 1} =
        projStabilizer '' {L : Submodule K (Fin n → K) | finrank K L = 1}) := by
  have hδ : ∀ W : Submodule K (Fin n → K),
      (projStabilizer W).map (dualAut n K : projectiveSL n K →* projectiveSL n K) =
        projStabilizer (dotOrth W) := fun W => by
    rw [dualAut, map_projStabilizer_descendAut, map_stabilizer_slGraphAut]
    rfl
  refine ⟨fun A B => (map_mul _ A B).symm, fun σ τ => (map_mul _ σ τ).symm, fun σ A => ?_, ?_,
    fun A => ?_, fun σ => ?_, fun A W => ?_, fun σ W => ?_, hδ, fun hn => ⟨?_, ?_⟩⟩
  · change descendAut n K _ * descendAut n K _ * (descendAut n K _)⁻¹ = descendAut n K _
    rw [← map_inv, ← map_mul, ← map_mul, slField_mul_slConjugation_mul_inv]
    rfl
  · rw [dualAut, ← map_mul, slGraph_mul_slGraph, map_one]
  · change descendAut n K _ * descendAut n K _ * descendAut n K _ = descendAut n K _
    rw [← map_mul, ← map_mul, slGraph_mul_slConjugation_mul_slGraph]
  · change descendAut n K _ * descendAut n K _ * descendAut n K _ = descendAut n K _
    rw [← map_mul, ← map_mul, slGraph_mul_slField_mul_slGraph]
  · change (projStabilizer W).map (descendAut n K _ : projectiveSL n K →* projectiveSL n K) = _
    rw [map_projStabilizer_descendAut, map_stabilizer_slConjugation]
    rfl
  · change (projStabilizer W).map (descendAut n K _ : projectiveSL n K →* projectiveSL n K) = _
    rw [map_projStabilizer_descendAut, map_stabilizer_slFieldAut]
    rfl
  · ext M
    constructor
    · rintro ⟨L, hL, rfl⟩
      refine ⟨dotOrth L, ?_, (hδ L).symm⟩
      change finrank K (dotOrth L) = n - 1
      rw [finrank_dotOrth, show finrank K L = 1 from hL]
    · rintro ⟨H, hH, rfl⟩
      refine ⟨dotOrth H, ?_, ?_⟩
      · change finrank K (dotOrth H) = 1
        rw [finrank_dotOrth, show finrank K H = n - 1 from hH]
        omega
      · change (projStabilizer (dotOrth H)).map _ = _
        rw [hδ, dotOrth_dotOrth]
  · ext M
    constructor
    · rintro ⟨H, hH, rfl⟩
      refine ⟨dotOrth H, ?_, (hδ H).symm⟩
      change finrank K (dotOrth H) = 1
      rw [finrank_dotOrth, show finrank K H = n - 1 from hH]
      omega
    · rintro ⟨L, hL, rfl⟩
      refine ⟨dotOrth L, ?_, ?_⟩
      · change finrank K (dotOrth L) = n - 1
        rw [finrank_dotOrth, show finrank K L = 1 from hL]
      · change (projStabilizer (dotOrth L)).map _ = _
        rw [hδ, dotOrth_dotOrth]

end LinearFlag

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.Quasithin.H13.A6.Aut20
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {F : Type} [Field F]

public theorem fieldAut_mem20 (σ : F ≃+* F) {u : projectiveSL 3 F} (hu : u ∈ projUnitriangular 3 F) :
    LinearFlag.fieldAut 3 F σ u ∈ projUnitriangular 3 F := by
  obtain ⟨U, hU, rfl⟩ := hu
  rw [fieldAut_proj]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨hlow, hdiag⟩ := mem_unitriangular.1 hU
  refine mem_unitriangular.2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, hlow i j hij, map_zero]
  · rw [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, hdiag i, map_one]

end CFSG.Quasithin.H13.A6.Aut20

namespace CFSG.Quasithin.SBd19F
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {k : Type} [Field k]

public theorem comm_of_conjAut_fixes [CharP k 2] {B : GL (Fin 3) k} {A : SpecialLinearGroup (Fin 3) k}
    (hA : A ∈ unitriangular 3 k) (h : conjAut 3 k B (proj 3 k A) = proj 3 k A) :
    (B : Matrix (Fin 3) (Fin 3) k) * (A : Matrix (Fin 3) (Fin 3) k) =
      (A : Matrix (Fin 3) (Fin 3) k) * (B : Matrix (Fin 3) (Fin 3) k) := by
  rw [conjAut_proj, proj_eq_proj_iff] at h
  obtain ⟨c, -, hc⟩ := mem_scalars.mp h
  set S := CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation 3 k B A
    with hSdef
  have hmul : ((S * (S⁻¹ * A) : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
      (S : Matrix (Fin 3) (Fin 3) k) *
        ((S⁻¹ * A : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) :=
    Matrix.SpecialLinearGroup.coe_mul _ _
  have hA' : (A : Matrix (Fin 3) (Fin 3) k) =
      (S : Matrix (Fin 3) (Fin 3) k) * Matrix.scalar (Fin 3) (c : k) :=
    calc (A : Matrix (Fin 3) (Fin 3) k)
        = ((S * (S⁻¹ * A) : SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) := by
          rw [mul_inv_cancel_left]
      _ = (S : Matrix (Fin 3) (Fin 3) k) * Matrix.scalar (Fin 3) (c : k) := by rw [hmul, hc]
  rw [hSdef, coe_slConjugation, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.mul_smul, mul_one] at hA'
  have htr := congrArg Matrix.trace hA'
  have hcyc : Matrix.trace ((B : Matrix (Fin 3) (Fin 3) k) * (A : Matrix (Fin 3) (Fin 3) k) *
      ((B⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) =
      Matrix.trace (A : Matrix (Fin 3) (Fin 3) k) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [Matrix.trace_smul, hcyc] at htr
  obtain ⟨-, hdiag⟩ := hA
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have htrA : Matrix.trace (A : Matrix (Fin 3) (Fin 3) k) = 1 := by
    rw [Matrix.trace_fin_three, hdiag 0, hdiag 1, hdiag 2]
    linear_combination h2
  rw [htrA] at htr
  have hc1 : (c : k) = 1 := by simpa using htr.symm
  rw [hc1, one_smul] at hA'
  calc (B : Matrix (Fin 3) (Fin 3) k) * (A : Matrix (Fin 3) (Fin 3) k)
      = ((B : Matrix (Fin 3) (Fin 3) k) * (A : Matrix (Fin 3) (Fin 3) k) *
        ((B⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) * (B : Matrix (Fin 3) (Fin 3) k) := by
        rw [mul_assoc ((B : Matrix (Fin 3) (Fin 3) k) * (A : Matrix (Fin 3) (Fin 3) k)),
          Units.inv_mul, mul_one]
    _ = (A : Matrix (Fin 3) (Fin 3) k) * (B : Matrix (Fin 3) (Fin 3) k) := by rw [← hA']

end CFSG.Quasithin.SBd19F

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseA
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] {p : ℕ}

public theorem fieldAut_conj_conjAut (σ : K ≃+* K) (g : GL (Fin p) K) :
    fieldAut p K σ * conjAut p K g * (fieldAut p K σ)⁻¹ =
      conjAut p K (GeneralLinearGroup.map (σ : K →+* K) g) :=
  (standard_automorphism_transport (K := K) (n := p)).2.2.1 σ g

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseA

namespace CFSG.ASVolI
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem burnsideF411_l3_map_projStab (A : GL (Fin 3) K) (σ : K ≃+* K)
    (W : Submodule K (Fin 3 → K)) :
    (projStabilizer W).map (conjAut 3 K A * fieldAut 3 K σ).toMonoidHom =
        projStabilizer ((coordImage σ W).map (mulVecLin (A : Matrix (Fin 3) (Fin 3) K))) ∧
      (projStabilizer W).map (conjAut 3 K A * fieldAut 3 K σ * dualAut 3 K).toMonoidHom =
        projStabilizer ((coordImage σ (dotOrth W)).map
          (mulVecLin (A : Matrix (Fin 3) (Fin 3) K))) := by
  obtain ⟨-, -, -, -, -, -, hA, hσ, hδ, -⟩ := standard_automorphism_transport (K := K) (n := 3)
  constructor
  · rw [show (conjAut 3 K A * fieldAut 3 K σ).toMonoidHom =
      (conjAut 3 K A).toMonoidHom.comp (fieldAut 3 K σ).toMonoidHom from rfl, ← Subgroup.map_map]
    rw [show (fieldAut 3 K σ).toMonoidHom = ((fieldAut 3 K σ : projectiveSL 3 K →* projectiveSL 3 K))
      from rfl, hσ, show (conjAut 3 K A).toMonoidHom =
        ((conjAut 3 K A : projectiveSL 3 K →* projectiveSL 3 K)) from rfl, hA]
  · rw [show (conjAut 3 K A * fieldAut 3 K σ * dualAut 3 K).toMonoidHom =
      (conjAut 3 K A).toMonoidHom.comp ((fieldAut 3 K σ).toMonoidHom.comp
        (dualAut 3 K).toMonoidHom) from rfl, ← Subgroup.map_map, ← Subgroup.map_map]
    rw [show (dualAut 3 K).toMonoidHom = ((dualAut 3 K : projectiveSL 3 K →* projectiveSL 3 K))
      from rfl, hδ, show (fieldAut 3 K σ).toMonoidHom =
        ((fieldAut 3 K σ : projectiveSL 3 K →* projectiveSL 3 K)) from rfl, hσ,
      show (conjAut 3 K A).toMonoidHom = ((conjAut 3 K A : projectiveSL 3 K →* projectiveSL 3 K))
        from rfl, hA]

end CFSG.ASVolI

namespace CFSG.ASVolI
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem burnsideF411_l3_proper (A : GL (Fin 3) K) (σ : K ≃+* K) {W : Submodule K (Fin 3 → K)}
    {w v : Fin 3 → K} (hw : w ∈ W) (hw0 : w ≠ 0) (hv : v ∉ W) :
    ⊥ < (coordImage σ W).map (mulVecLin (A : Matrix (Fin 3) (Fin 3) K)) ∧
      (coordImage σ W).map (mulVecLin (A : Matrix (Fin 3) (Fin 3) K)) < ⊤ := by
  have hAinv : ∀ x, ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ
      ((A : Matrix (Fin 3) (Fin 3) K) *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot => ?_, lt_top_iff_ne_top.mpr fun htop => ?_⟩
  · have hmem : (A : Matrix (Fin 3) (Fin 3) K) *ᵥ (fun i => σ (w i)) ∈
        (coordImage σ W).map (mulVecLin (A : Matrix (Fin 3) (Fin 3) K)) :=
      ⟨_, coord_mem_coordImage hw, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    apply hw0
    have h1 := hAinv (fun i => σ (w i))
    rw [hmem, Matrix.mulVec_zero] at h1
    funext i
    have := congrFun h1 i
    simpa using this.symm
  · have hmem : (A : Matrix (Fin 3) (Fin 3) K) *ᵥ (fun i => σ (v i)) ∈
        (coordImage σ W).map (mulVecLin (A : Matrix (Fin 3) (Fin 3) K)) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨x, hx, hxe⟩ := hmem
    have hx' : x = fun i => σ (v i) := by
      have := congrArg (fun y => ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ y) hxe
      simp only [mulVecLin_apply] at this
      rwa [hAinv, hAinv] at this
    have hx2 : (fun i => σ (v i)) ∈ coordImage σ W := hx' ▸ hx
    rw [mem_coordImage] at hx2
    apply hv
    simpa using hx2

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem burnsideF411_coordImage_flagSpace (σ : K ≃+* K) (i : ℕ) :
    coordImage σ (flagSpace 3 K i) = flagSpace 3 K i := by
  ext v
  rw [mem_coordImage, mem_flagSpace, mem_flagSpace]
  simp

end CFSG.ASVolI

namespace CFSG.EvenSmallLie.UnitarySix.YamadaInputs
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification
open scoped MatrixGroups
variable {n : ℕ} {F : Type} [Field F]

public theorem slGraph_mul_slConjugation (A : GL (Fin n) F) :
    CatalogueBGraphForm.slGraphAut n F * CatalogueBHigherLinearAction.slConjugation n F A =
      CatalogueBHigherLinearAction.slConjugation n F (GeneralLinearGroup.inverseTranspose A) *
        CatalogueBGraphForm.slGraphAut n F := by
  rw [← slGraph_mul_slConjugation_mul_slGraph, mul_assoc, slGraph_mul_slGraph, mul_one]

end CFSG.EvenSmallLie.UnitarySix.YamadaInputs

namespace CFSG.Quasithin.SteinbergBS
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups Pointwise
variable {F : Type} [Field F]

public theorem _root_.CFSG.HardMathSupport.Curtis.UnitaryLevi.LinA.finrank_coordImage' {n : ℕ} (σ : F ≃+* F) (W : Submodule F (Fin n → F)) :
    Module.finrank F (coordImage σ W) = Module.finrank F W := by
  let j : W ≃+ coordImage σ W :=
    { toFun := fun w => ⟨fun i => σ (w.1 i), coord_mem_coordImage w.2⟩
      invFun := fun v => ⟨fun i => σ.symm (v.1 i), v.2⟩
      left_inv := fun w => by ext i; simp
      right_inv := fun v => by ext i; simp
      map_add' := fun v w => by ext i; simp }
  have h := rank_eq_of_equiv_equiv (σ : F → F) j σ.bijective (fun r w => by
    refine Subtype.ext (funext fun i => ?_)
    show σ (((r • w : W) : Fin n → F) i) = (σ r • (j w : coordImage σ W) : Fin n → F) i
    simp [j])
  rw [Module.finrank, Module.finrank, h]

end CFSG.Quasithin.SteinbergBS

namespace CFSG.Quasithin.H13.TorusComm
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped Pointwise
variable {k : Type} [Field k]

public theorem fieldAut_mem_projUpper (σ : k ≃+* k) {u : projectiveSL 3 k}
    (hu : u ∈ projUpperTriangular 3 k) : fieldAut 3 k σ u ∈ projUpperTriangular 3 k := by
  obtain ⟨g, hg, rfl⟩ := hu
  rw [fieldAut_proj]
  exact ⟨_, fieldAut_map_mem_upper σ hg, rfl⟩

end CFSG.Quasithin.H13.TorusComm

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem isPerfect_projectiveSL3 (F : Type) [Field F] : Group.IsPerfect (projectiveSL 3 F) := by
  have : Group.IsPerfect (SpecialLinearGroup (Fin 3) F) :=
    ClassicalModels.specialLinear_isPerfect_of_three_le le_rfl
  exact Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective (scalars 3 F))

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.Quasithin.B69
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem finrank_coordImage [Finite K] (σ : K ≃+* K) (W : Submodule K (Fin 3 → K)) :
    Module.finrank K (coordImage σ W) = Module.finrank K W := by
  have e : W ≃ coordImage σ W :=
    { toFun := fun w => ⟨fun i => σ (w.1 i), coord_mem_coordImage w.2⟩
      invFun := fun v => ⟨fun i => σ.symm (v.1 i), v.2⟩
      left_inv := fun w => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have h1 : Nat.card ↥(coordImage σ W) = Nat.card K ^ Module.finrank K (coordImage σ W) :=
    Module.natCard_eq_pow_finrank (K := K) (V := coordImage σ W)
  have h2 : Nat.card ↥W = Nat.card K ^ Module.finrank K W :=
    Module.natCard_eq_pow_finrank (K := K) (V := W)
  have h3 : Nat.card ↥(coordImage σ W) = Nat.card ↥W := (Nat.card_congr e).symm
  rw [h1, h2] at h3
  exact Nat.pow_right_injective (Finite.one_lt_card (α := K)) h3

end CFSG.Quasithin.B69
