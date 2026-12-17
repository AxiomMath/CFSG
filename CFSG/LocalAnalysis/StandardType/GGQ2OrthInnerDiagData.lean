module

public import CFSG.LocalAnalysis.StandardType.GGQ2OrthStatements
import CFSG.LocalAnalysis.StandardType.GGQ2OrthPlaneForm
import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyOrthTorusForms
import CFSG.LocalAnalysis.StandardType.GGFusionShadowOrthogonal
import CFSG.LocalAnalysis.StandardType.GGTableBTransport
import CFSG.GroupTheory.WeirSylow.OrthogonalModels
import CFSG.Assembly.GL83LieDefs
import CFSG.ClassicalGroups.Alternating.TransvectionGenerationTwo

public section

namespace CFSG.StandardType.GGQ2Frame.OrthPlacement

open CFSG CFSG.Assembly CFSG.StandardType

private theorem oid_ggLAut_congr {G : Type} [Group G] (L : Subgroup G) {R R' : Type} [Group R]
    [Group R'] (θ : ↥L ⧸ Subgroup.center ↥L ≃* R) (θ' : ↥L ⧸ Subgroup.center ↥L ≃* R')
    (g : Subgroup.normalizer (L : Set G)) :
    ggLAut L θ' g = MulAut.congr (θ.symm.trans θ') (ggLAut L θ g) := by
  ext x
  obtain ⟨q, rfl⟩ := θ'.surjective x
  induction q using QuotientGroup.induction_on with
  | H l =>
      rw [ggLAut_apply, MulAut.congr_apply]
      simp only [MulEquiv.trans_apply, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply,
        MulEquiv.symm_symm]
      rw [ggLAut_apply]
      simp

private noncomputable def oid_omegaEquivOfIsometry {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {K : Type} [Field K] {Q : QuadraticForm K (ι → K)}
    {Q' : QuadraticForm K (ι' → K)} (e : Q.IsometryEquiv Q') :
    ↥(LargeEvenOmega (⇑Q)) ≃* ↥(LargeEvenOmega (⇑Q')) :=
  (Subgroup.equivMapOfInjective (LargeEvenOmega (⇑Q))
      (ggFusionShadow_glLinConj e.toLinearEquiv).toMonoidHom
      (ggFusionShadow_glLinConj e.toLinearEquiv).injective).trans
    (MulEquiv.subgroupCongr
      (ggFusionShadow_map_statedOmega_glLinConj e.toLinearEquiv (fun v => e.map_app v)))

public theorem oid_orthInnerDiagData_holds_aux : OrthInnerDiagData := by
  intro G _ _ H E t δ h h4
  obtain ⟨hperf, lab, _, hraw⟩ := h
  obtain ⟨_, _, _, _, hQ⟩ := largeEvenRawDatum_exists hraw
  obtain ⟨_, _, _, hlab', _, _⟩ := hQ
  subst lab
  by_cases ht : Even t
  · have hlabD : planeAmbientLabel (.orthogonal δ) t =
        (⟨.D, t + δ.val, 1⟩ : LargeEvenLabel) := by
      simp [planeAmbientLabel, ht]
    rw [hlabD] at hraw
    simp only [LargeEvenRawDatumLegacy] at hraw
    split_ifs at hraw with h3
    · omega
    obtain ⟨K, hKf, hKfin, hKq, hQR⟩ := hraw
    obtain ⟨-, -, θ₀, -, hEN', hInd'⟩ := hQR
    have hK2 : Nat.card K = 2 := by simpa using hKq
    have hftK : Fintype K := Fintype.ofFinite K
    have hcharK : CharP K 2 := by
      apply charP_of_card_eq_prime_pow (R := K) (p := 2) (f := 1)
      simpa [Nat.card_eq_fintype_card] using hK2
    have hdim : Module.finrank K (Fin (t + δ.val) ⊕ Fin (t + δ.val) → K) =
        2 * (t + δ.val) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      ring
    rcases CFSG.GroupTheory.WeirSylow.exists_isometry_quadPlus_or_quadMinus
        (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ)
        (CFSG.StandardType.GGQ2Frame.OrthBlocks.nondegenerate_planeQForm
          (K := K) (t := t) (δ := δ))
        (n := t + δ.val) (by omega) hdim with hplus | ⟨b, c, hirr, hne⟩
    ·
      obtain ⟨e⟩ := hplus
      let eqv : LargeEvenProj (LargeEvenOmega (LargeEvenQPlus K (t + δ.val))) ≃*
          ↥(CFSG.StandardType.GGQ2Frame.OrthBlocks.omegaQ (K := K) t δ) :=
        (CFSG.StandardType.TableBOrth.projMkEquiv
          (CFSG.StandardType.TableBOrth.scalars_subgroupOf_omegaPlus_eq_bot
            (K := K) (m := t + δ.val) (by omega))).symm.trans
          ((MulEquiv.subgroupCongr (congrArg LargeEvenOmega
            (CFSG.StandardType.TableBOrth.coe_qPlusForm
              (K := K) (t + δ.val)).symm)).trans
            ((oid_omegaEquivOfIsometry
              (Q := CFSG.StandardType.TableBOrth.qPlusForm K (t + δ.val))
              (Q' := CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) e.symm).trans
              (MulEquiv.subgroupCongr (congrArg LargeEvenOmega
                (CFSG.StandardType.GGQ2Frame.OrthBlocks.coe_planeQForm
                  (K := K) (t := t) (δ := δ))))))
      refine ⟨K, inferInstance, inferInstance, inferInstance, hK2, hperf,
        θ₀.trans eqv, hEN', ?_⟩
      intro b hb
      obtain ⟨r, hr⟩ := ggLAut_mem_of_induces H θ₀ hEN' hInd' hb
      refine ⟨eqv r, ?_⟩
      rw [oid_ggLAut_congr H θ₀ (θ₀.trans eqv) ⟨b, hEN' hb⟩, ← hr]
      rw [show θ₀.symm.trans (θ₀.trans eqv) = eqv from by
        ext x
        simp [MulEquiv.trans_apply]]
      exact (congr_conj' eqv r).symm
    ·
      obtain ⟨e⟩ := hne
      have hcs : OrdPNsOm.charSum
            (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) ⊤ =
          (-2 : ℤ) ^ t * 2 ^ δ.val :=
        CFSG.StandardType.GGQ2Frame.OrthBlocks.charSum_planeQForm
          (K := K) (t := t) (δ := δ) hK2
      have hminus : OrdPNsOm.charSum
            (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) b c) ⊤ =
          -(2 : ℤ) ^ (t + δ.val) := by
        have h := (OrthTorus.charSum_qMinusForm (K := K) (m := t + δ.val - 1)
          (b := b) (c := c) hirr).1
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ t + δ.val), hK2] at h
      have hqi : (CFSG.LieType.Universal.Spin.quadMinus (t + δ.val) K b c).IsometryEquiv
          (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) b c) := by
        suffices h : (CFSG.LieType.Universal.Spin.quadMinus
            (t + δ.val - 1 + 1) K b c).IsometryEquiv
            (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) b c) by
          rwa [Nat.sub_add_cancel (show 1 ≤ t + δ.val by omega)] at h
        exact (CFSG.StandardType.TableBOrth.qMinusIsometry (K := K) (t + δ.val - 1) b c).symm
      have h1 : OrdPNsOm.charSum
            (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) ⊤ =
          OrdPNsOm.charSum
            (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) b c) ⊤ :=
        (OrthTorus.charSum_top_congr e).trans (OrthTorus.charSum_top_congr hqi)
      have hAB : (-2 : ℤ) ^ t * 2 ^ δ.val = -(2 : ℤ) ^ (t + δ.val) := by
        rw [← hcs, h1, hminus]
      have hneg : (-2 : ℤ) ^ t = 2 ^ t := by
        rw [show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow, ht.neg_one_pow, one_mul]
      have h2 : (-2 : ℤ) ^ t * 2 ^ δ.val = (2 : ℤ) ^ (t + δ.val) := by
        rw [hneg, ← pow_add]
      have hpos : (0 : ℤ) < 2 ^ (t + δ.val) := pow_pos (by norm_num) _
      linarith
  ·
    have hlabD : planeAmbientLabel (.orthogonal δ) t =
        (⟨.twD, t + δ.val, 1⟩ : LargeEvenLabel) := by
      simp [planeAmbientLabel, ht]
    rw [hlabD] at hraw
    simp only [LargeEvenRawDatumLegacy] at hraw
    split_ifs at hraw with h2 h3
    · omega
    · omega
    obtain ⟨K, hKf, hKfin, hKq, b, c, hirr, hQR⟩ := hraw
    obtain ⟨-, -, θ₀, -, hEN', hInd'⟩ := hQR
    have hK2 : Nat.card K = 2 := by simpa using hKq
    have hftK : Fintype K := Fintype.ofFinite K
    have hcharK : CharP K 2 := by
      apply charP_of_card_eq_prime_pow (R := K) (p := 2) (f := 1)
      simpa [Nat.card_eq_fintype_card] using hK2
    obtain ⟨hb, hc⟩ := LocalAnalysis.UniquenessCase.PartTwo.s16k_minus_bc_eq_one hK2 hirr
    subst b
    subst c
    have hdim : Module.finrank K (Fin (t + δ.val) ⊕ Fin (t + δ.val) → K) =
        2 * (t + δ.val) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      ring
    rcases CFSG.GroupTheory.WeirSylow.exists_isometry_quadPlus_or_quadMinus
        (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ)
        (CFSG.StandardType.GGQ2Frame.OrthBlocks.nondegenerate_planeQForm
          (K := K) (t := t) (δ := δ))
        (n := t + δ.val) (by omega) hdim with hplus | ⟨b₀, c₀, hirr₀, hne⟩
    ·
      obtain ⟨e⟩ := hplus
      have hcs : OrdPNsOm.charSum
            (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) ⊤ =
          (-2 : ℤ) ^ t * 2 ^ δ.val :=
        CFSG.StandardType.GGQ2Frame.OrthBlocks.charSum_planeQForm
          (K := K) (t := t) (δ := δ) hK2
      have hq : OrdPNsOm.charSum
            (CFSG.StandardType.TableBOrth.qPlusForm K (t + δ.val)) ⊤ =
          (2 : ℤ) ^ (t + δ.val) := by
        have h := OrthTorus.charSum_qPlusForm (K := K) (n := t + δ.val - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ t + δ.val), hK2] at h
      have h1 : OrdPNsOm.charSum
            (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) ⊤ =
          OrdPNsOm.charSum
            (CFSG.StandardType.TableBOrth.qPlusForm K (t + δ.val)) ⊤ :=
        OrthTorus.charSum_top_congr e
      have hodd : Odd t := Nat.not_even_iff_odd.mp ht
      have hneg : (-2 : ℤ) ^ t = -(2 : ℤ) ^ t := by
        rw [show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow, hodd.neg_one_pow, neg_one_mul]
      have hAB : (-2 : ℤ) ^ t * 2 ^ δ.val = (2 : ℤ) ^ (t + δ.val) := by
        rw [← hcs, h1, hq]
      have h2 : (-2 : ℤ) ^ t * 2 ^ δ.val = -(2 : ℤ) ^ (t + δ.val) := by
        rw [hneg, neg_mul, ← pow_add]
      have hpos : (0 : ℤ) < 2 ^ (t + δ.val) := pow_pos (by norm_num) _
      linarith
    ·
      obtain ⟨e⟩ := hne
      obtain ⟨hb₀, hc₀⟩ := LocalAnalysis.UniquenessCase.PartTwo.s16k_minus_bc_eq_one hK2 hirr₀
      subst b₀
      subst c₀
      have hqi : (CFSG.LieType.Universal.Spin.quadMinus (t + δ.val) K 1 1).IsometryEquiv
          (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) 1 1) := by
        suffices h : (CFSG.LieType.Universal.Spin.quadMinus
            (t + δ.val - 1 + 1) K 1 1).IsometryEquiv
            (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) 1 1) by
          rwa [Nat.sub_add_cancel (show 1 ≤ t + δ.val by omega)] at h
        exact (CFSG.StandardType.TableBOrth.qMinusIsometry (K := K) (t + δ.val - 1) 1 1).symm
      let e₂ : (CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ).IsometryEquiv
          (CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) 1 1) :=
        e.trans hqi
      let eqv : LargeEvenProj (LargeEvenOmega (LargeEvenQMinus (K := K) (t + δ.val - 1) 1 1)) ≃*
          ↥(CFSG.StandardType.GGQ2Frame.OrthBlocks.omegaQ (K := K) t δ) :=
        (CFSG.StandardType.TableBOrth.projMkEquiv
          (CFSG.StandardType.TableBOrth.scalars_subgroupOf_omegaMinus_eq_bot
            (K := K) (m := t + δ.val - 1) 1 1)).symm.trans
          ((MulEquiv.subgroupCongr (congrArg LargeEvenOmega
            (CFSG.StandardType.TableBOrth.coe_qMinusForm
              (K := K) (m := t + δ.val - 1) (b := 1) (c := 1)).symm)).trans
            ((oid_omegaEquivOfIsometry
              (Q := CFSG.StandardType.TableBOrth.qMinusForm K (t + δ.val - 1) 1 1)
              (Q' := CFSG.StandardType.GGQ2Frame.OrthBlocks.planeQForm K t δ) e₂.symm).trans
              (MulEquiv.subgroupCongr (congrArg LargeEvenOmega
                (CFSG.StandardType.GGQ2Frame.OrthBlocks.coe_planeQForm
                  (K := K) (t := t) (δ := δ))))))
      refine ⟨K, inferInstance, inferInstance, inferInstance, hK2, hperf,
        θ₀.trans eqv, hEN', ?_⟩
      intro b hb
      obtain ⟨r, hr⟩ := ggLAut_mem_of_induces H θ₀ hEN' hInd' hb
      refine ⟨eqv r, ?_⟩
      rw [oid_ggLAut_congr H θ₀ (θ₀.trans eqv) ⟨b, hEN' hb⟩, ← hr]
      rw [show θ₀.symm.trans (θ₀.trans eqv) = eqv from by
        ext x
        simp [MulEquiv.trans_apply]]
      exact (congr_conj' eqv r).symm

end CFSG.StandardType.GGQ2Frame.OrthPlacement
