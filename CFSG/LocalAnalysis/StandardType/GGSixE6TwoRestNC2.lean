module

public import CFSG.LocalAnalysis.StandardType.GGSixE6TwoJEq
public import CFSG.LocalAnalysis.StandardType.GGSixE6TwoRestBasic
public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2SpecialLinear
public import CFSG.LocalAnalysis.StandardType.GGRootNormInnerRankOne

public section

namespace CFSG.StandardType.GGSixE6Two

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.Open CFSG.SeitzReduction
  CFSG.StandardType.GGHalf CFSG.Timmesfeld.LieEmbed CFSG.LieType.Steinberg.Adjoint
  CFSG.LinearAlgebra.RootGroupSL CFSG.LieType.Universal
open Matrix

private theorem e6n2_h02 : (0 : Fin 3) ≠ 2 := by decide

private noncomputable def e6n2_e3 : DSpace F4 F4 ≃ₗ[F4] (Fin 3 → F4) where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun f := (f 0, f 1, f 2)
  map_add' u v := by
    ext i; fin_cases i <;> simp
  map_smul' c v := by
    ext i; fin_cases i <;> simp
  left_inv v := by
    ext <;> simp
  right_inv f := by
    ext i; fin_cases i <;> simp

private noncomputable def e6n2_eD :
    SpecialLinearGroup F4 (DSpace F4 F4) ≃* Matrix.SpecialLinearGroup (Fin 3) F4 :=
  (SpecialLinearGroup.congr_linearEquiv e6n2_e3).trans
    (Matrix.SpecialLinearGroup.toLin'_equiv).symm

private theorem e6n2_eD_rootElt (t : F4) :
    e6n2_eD (rootElt F4 F4 t) = Matrix.SpecialLinearGroup.transvection e6n2_h02 t := by
  apply Matrix.SpecialLinearGroup.toLin'_equiv.injective
  show Matrix.SpecialLinearGroup.toLin'_equiv
      ((SpecialLinearGroup.congr_linearEquiv e6n2_e3).trans
        (Matrix.SpecialLinearGroup.toLin'_equiv).symm (rootElt F4 F4 t)) = _
  rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  apply SpecialLinearGroup.ext
  intro v
  rw [SpecialLinearGroup.congr_linearEquiv_apply_apply]
  show e6n2_e3 (rootEquiv F4 F4 t (e6n2_e3.symm v)) =
    (Matrix.SpecialLinearGroup.toLin'_equiv (Matrix.SpecialLinearGroup.transvection e6n2_h02 t)) v
  rw [show (Matrix.SpecialLinearGroup.toLin'_equiv
        (Matrix.SpecialLinearGroup.transvection e6n2_h02 t)) v =
      Matrix.SpecialLinearGroup.toLin' (Matrix.SpecialLinearGroup.transvection e6n2_h02 t) v
      from rfl]
  rw [SpecialLinearGroup.toLin'_apply,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq]
  ext i; fin_cases i <;>
    simp [e6n2_e3, rootEquiv, shearE, LinearMap.mulLeft_apply, mul_comm]

private theorem e6n2_rootSL_map_eD :
    (rootSL F4 F4 F4).map e6n2_eD.toMonoidHom = SpecialLinear.rootSubgroup 2 F4 e6n2_h02 := by
  ext g
  rw [Subgroup.mem_map_equiv]
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := mem_rootSL_iff.mp hg
    have hge : e6n2_eD.symm g = rootElt F4 F4 t := Subtype.ext ht
    have hg' : g = e6n2_eD (rootElt F4 F4 t) := by
      rw [← hge, MulEquiv.apply_symm_apply]
    rw [hg', e6n2_eD_rootElt]
    exact SpecialLinear.transvection_mem_rootSubgroup e6n2_h02 t
  · intro hg
    obtain ⟨t, ht⟩ := (SpecialLinear.mem_rootSubgroup e6n2_h02 g).mp hg
    have hge : e6n2_eD.symm g = rootElt F4 F4 t := by
      rw [← ht, ← e6n2_eD_rootElt t, MulEquiv.symm_apply_apply]
    simpa [hge] using rootElt_mem_rootSL t

private theorem e6n2_top_symm_map {E : Type*} [Group E] (R : Subgroup E) :
    R.map (Subgroup.topEquiv (G := E)).symm.toMonoidHom = R.subgroupOf (⊤ : Subgroup E) := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Subgroup.mem_subgroupOf] using hy
  · intro hx
    exact ⟨x.1, Subgroup.mem_subgroupOf.mp hx, Subtype.ext rfl⟩

private theorem e6n2_rootSubgroup_map_phi :
    (SpecialLinear.rootSubgroup 2 F4 e6n2_h02).map
        ((E6Pilot.slToAdjointE6 F2).comp (resSL 3)) = rE := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨c, rfl⟩ := (SpecialLinear.mem_rootSubgroup e6n2_h02 g).mp hg
    rcases f4_cases c with rfl | rfl | rfl | rfl
    · rw [Matrix.SpecialLinearGroup.transvection_coeff_zero e6n2_h02, map_one]
      exact rE.one_mem
    · rw [Phi_transvection_one 0 2 e6n2_h02]
      exact Subgroup.subset_closure (Or.inl rfl)
    · rw [Phi_transvection_omega 0 2 e6n2_h02]
      exact Subgroup.subset_closure (Or.inr rfl)
    · rw [GGHalf.f4Omega_sq_eq, Matrix.SpecialLinearGroup.transvection_add, map_mul,
        Phi_transvection_omega 0 2 e6n2_h02, Phi_transvection_one 0 2 e6n2_h02]
      exact rE.mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl))
  · rw [rE, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [← Phi_transvection_one 0 2 e6n2_h02]
      exact Subgroup.mem_map.mpr
        ⟨_, SpecialLinear.transvection_mem_rootSubgroup e6n2_h02 1, rfl⟩
    · rw [← Phi_transvection_omega 0 2 e6n2_h02]
      exact Subgroup.mem_map.mpr
        ⟨_, SpecialLinear.transvection_mem_rootSubgroup e6n2_h02 f4Omega, rfl⟩


theorem ggRootNormNoCentral_rE_jE :
    GGRootNormNoCentral (rE.subgroupOf jE) := by
  have hcard : 4 ≤ Nat.card F4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  let φ : Matrix.SpecialLinearGroup (Fin 3) F4 →* EC :=
    (E6Pilot.slToAdjointE6 F2).comp (resSL 3)
  have hφinj : Function.Injective φ := by
    intro a b hab
    exact resSL_injective 3 (iota_injective hab)
  have hφker : φ.ker = ⊥ := (MonoidHom.ker_eq_bot_iff φ).mpr hφinj
  have hNCtop : GGRootNoCentralAt
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F4))
      (SpecialLinear.rootSubgroup 2 F4 e6n2_h02) := by
    have hSL : GGRootNoCentralAt
        (⊤ : Subgroup (SpecialLinearGroup F4 (DSpace F4 F4))) (rootSL F4 F4 F4) :=
      LieKnownR2.SpecialLinearNC.ggRootNoCentralAt_top_rootSL (k := F4) (X := F4)
        (by simp [Module.finrank_self]) (Or.inl hcard)
    have h := LieKnownR2.SpecialLinearNC.noCentral_top_map_mulEquiv e6n2_eD hSL
    rwa [e6n2_rootSL_map_eD] at h
  have hNC : GGRootNoCentralAt jE rE := by
    have hR2 : IsPGroup 2 (SpecialLinear.rootSubgroup 2 F4 e6n2_h02) :=
      LieKnownR2.SpecialLinearNC.isPGroup_rootSubgroup e6n2_h02
    have h := LieKnownR2.SpecialLinearNC.ggRootNoCentralAt_map_of_odd_central_ker
      φ (by rw [hφker]; exact bot_le) (by rw [hφker]; simp) hR2 hNCtop
    rw [show φ.range = jE from ?_, e6n2_rootSubgroup_map_phi] at h
    exact h
    rw [show φ = (E6Pilot.slToAdjointE6 F2).comp (resSL 3) from rfl, MonoidHom.range_comp,
      show (resSL 3).range = sl3four from rfl]
    exact jE_eq.symm
  exact LieKnownR2.POmega.forms_noCentral_of_noCentralAt rE_le_jE hNC

theorem ggRootNormInner_rE_jE :
    GGRootNormInner (rE.subgroupOf jE) := by
  have hcard : 4 ≤ Nat.card F4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  let φ : Matrix.SpecialLinearGroup (Fin 3) F4 →* EC :=
    (E6Pilot.slToAdjointE6 F2).comp (resSL 3)
  have hφinj : Function.Injective φ := by
    intro a b hab
    exact resSL_injective 3 (iota_injective hab)
  let Φ : SpecialLinearGroup F4 (DSpace F4 F4) →* EC := φ.comp e6n2_eD.toMonoidHom
  have hΦinj : Function.Injective Φ := hφinj.comp e6n2_eD.injective
  have hK : (⊤ : Subgroup (SpecialLinearGroup F4 (DSpace F4 F4))).map Φ = jE := by
    rw [show Φ = φ.comp e6n2_eD.toMonoidHom from rfl]
    rw [Subgroup.map_top, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr e6n2_eD.surjective, Subgroup.map_top,
      show φ = (E6Pilot.slToAdjointE6 F2).comp (resSL 3) from rfl, MonoidHom.range_comp,
      show (resSL 3).range = sl3four from rfl]
    exact jE_eq.symm
  have hR : (rootSL F4 F4 F4).map Φ = rE := by
    rw [show Φ = φ.comp e6n2_eD.toMonoidHom from rfl, ← Subgroup.map_map,
      show (rootSL F4 F4 F4).map e6n2_eD.toMonoidHom =
        SpecialLinear.rootSubgroup 2 F4 e6n2_h02 from e6n2_rootSL_map_eD]
    exact e6n2_rootSubgroup_map_phi
  have hroot : GGRootNormInner ((rootSL F4 F4 F4).subgroupOf
      (⊤ : Subgroup (SpecialLinearGroup F4 (DSpace F4 F4)))) := by
    rw [← e6n2_top_symm_map (rootSL F4 F4 F4)]
    exact ggRootNormInner_map_mulEquiv
      (Subgroup.topEquiv (G := SpecialLinearGroup F4 (DSpace F4 F4))).symm
      (ggRootNormInner_rootSL_rankOne (k := F4) hcard)
  exact ggRootNormInner_of_map_injective Φ hΦinj hK hR hroot

end CFSG.StandardType.GGSixE6Two
