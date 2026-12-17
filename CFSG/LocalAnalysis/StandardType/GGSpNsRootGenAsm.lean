module

public import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenDefs
public import CFSG.LocalAnalysis.StandardType.GGTorusRootGenAvoidModel
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenDefs
import CFSG.LocalAnalysis.StandardType.GGOmegaPlusRootGenDefs
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenForm
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenPlane
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenGen
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenSign
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenCompPair
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenCompSign
import CFSG.LocalAnalysis.StandardType.GGSpNsRootGenFrame
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenTorus
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenWeyl
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenComp
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenGenA
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenGenB
import CFSG.LocalAnalysis.StandardType.GGOmegaPlusRootGenWeyl
import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentySpCoord
import CFSG.Shared.LocalAnalysis.StandardType.GGOmegaNsRootGenWeyl_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.StandardType.SpNsRootGen

open Polynomial QuadraticMap Multiplicative CFSG.ClassicalGroups.Alternating
  CFSG.RankThree.Classical2 CFSG.LocalAnalysis.GLTheoremA.S172C.Cent
  CFSG.StandardType.OmNsRootGen

section Weyl

variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {Q : QuadraticForm F V} {p : ℕ} {k : ℕ} {U : Fin k → Submodule F V}
  {e : Fin k → ↥(orthDerived Q)} {E : Subgroup ↥(orthDerived Q)} {u : Fin k → V} {c t : F}

end Weyl

variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

theorem ggTorusModelAt_gsp {B : LinearMap.BilinForm F V} (hB : B.IsAlt)
    (hBn : B.Nondegenerate) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ Nat.card F + 1)
    (hF4 : 4 ≤ Nat.card F) {ℓ : ℕ} (hdim : Module.finrank F V = 2 * ℓ) (hℓ : 3 ≤ ℓ)
    {E : Subgroup (Gsp B)} (hE : CFSG.Open.IsElemAbelian p E)
    (hsc : ∀ g : Gsp B, (∀ x ∈ E, g * x = x * g) → g ^ p = 1 → g ∈ E) :
    CFSG.StandardType.GGTorusModelAt p E := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Gsp B) := RealKGSpRoot.finite_gsp B
  have hodd : Odd (Nat.card E) := by
    have hpg : IsPGroup p E := fun x => ⟨1, Subtype.ext (by simpa using hE.2 x x.2)⟩
    obtain ⟨n, hn⟩ := hpg.exists_card_eq
    rw [hn]
    exact (hp.odd_of_ne_two hp2).pow
  obtain ⟨Q, rfl, hQE⟩ := exists_invariant_quadraticForm hB hBn hodd
  have h3 : 3 ≤ ℓ := hℓ
  have h6 : 6 ≤ Module.finrank F V := by omega
  have hEΩ : E ≤ (omegaToGsp Q).range := fun g hg =>
    mem_range_omegaToGsp_of_pow_eq_one hBn h6 (hQE g hg) (hp.odd_of_ne_two hp2) (hE.2 g hg)
  obtain ⟨U, e, u, c, t, hC, htop⟩ := exists_coherentFrame_of_selfCentralizing_gsp hBn hp hp2 hpq
    hdim h3 hE hEΩ hsc fun W hW2 hWn => exists_orderOf_eq_mem_gspFixPerp hB hBn hW2 hWn hp hpq
  obtain ⟨τ, hτinj, hτrange, hτc, hact⟩ := exists_frameTorus hC.toIsPlaneFrame hp
  have hUn : ∀ a, (LinearMap.BilinForm.restrict (QuadraticMap.polarBilin Q) (U a)).Nondegenerate :=
    fun a => hC.nondeg a
  have : Nonempty (OmPlusIdx ℓ) := by
    refine ⟨(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩, false)⟩
    simp [Fin.lt_def]
  have htopb : ∀ b : Fin ℓ,
      (omegaToGsp Q).range ⊔ gspFixPerp (QuadraticMap.polarBilin Q) (U b) = ⊤ := fun b =>
    range_omegaToGsp_sup_gspFixPerp_eq_top hBn hF4 hdim h3 (hC.finrank_eq b) (hC.nondeg b)
      fun _ hv hQv =>
        eq_zero_of_quad_eq_zero_of_not_isPlusType (hC.finrank_eq b) (hC.not_isPlusType b) hv hQv
  let w : OmPlusIdx ℓ ⊕ Fin ℓ → Gsp (QuadraticMap.polarBilin Q) := Sum.elim
    (fun x => omegaToGsp Q (cond x.2
      ⟨signedSwap Q e u c t x.1.1.1 x.1.1.2, signedSwap_mem_orthDerived hBn hdim h3 hC⟩
      ⟨frameSwap Q e u c t x.1.1.1 x.1.1.2, frameSwap_mem_orthDerived hBn hdim h3⟩))
    (frameSignSwap Q e u c t)
  let S : OmPlusIdx ℓ ⊕ Fin ℓ → Subgroup (Gsp (QuadraticMap.polarBilin Q)) := Sum.elim
    (fun x => (pairBlock Q e t x.1.1.1 x.1.1.2 x.2).map (omegaToGsp Q))
    (fun a => gspFixPerp (QuadraticMap.polarBilin Q) (U a))
  refine ⟨ℓ, (omegaToGsp Q).comp τ, OmPlusIdx ℓ ⊕ Fin ℓ, w,
    Sum.elim (omPlusRefl p) SpCoord.sgnAut, S, ⟨Sum.inr ⟨0, by omega⟩⟩,
    (omegaToGsp_injective Q).comp hτinj, ?_, ?_, ?_, ?_, sumElim_omPlusRefl_sgnAut_injective hp hp2,
    ?_, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, hτrange]
    exact Subgroup.map_comap_eq_self hEΩ
  · rintro (⟨⟨⟨i, j⟩, hij⟩, b⟩ | a) f
    · cases b
      · show omegaToGsp Q ⟨frameSwap Q e u c t i j, frameSwap_mem_orthDerived hBn hdim h3⟩ *
            omegaToGsp Q (τ f) *
            (omegaToGsp Q ⟨frameSwap Q e u c t i j, frameSwap_mem_orthDerived hBn hdim h3⟩)⁻¹ =
          omegaToGsp Q (τ (omPlusRefl p (⟨(i, j), hij⟩, false) f))
        rw [← map_inv, ← map_mul, ← map_mul,
          OmNsRootGen.frameSwap_conj_omPlusRefl_false hBn hdim h3 hC τ hτc hij f]
      · show omegaToGsp Q ⟨signedSwap Q e u c t i j, signedSwap_mem_orthDerived hBn hdim h3 hC⟩ *
            omegaToGsp Q (τ f) *
            (omegaToGsp Q
              ⟨signedSwap Q e u c t i j, signedSwap_mem_orthDerived hBn hdim h3 hC⟩)⁻¹ =
          omegaToGsp Q (τ (omPlusRefl p (⟨(i, j), hij⟩, true) f))
        rw [← map_inv, ← map_mul, ← map_mul,
          OmNsRootGen.signedSwap_conj_omPlusRefl_true hBn hdim h3 hC τ hτc hij f]
    · exact frameSignSwap_conj_torus hBn hp hC τ hτc a f
  · rintro (x | a)
    · exact omPlusRefl_mul_self x
    · show SpCoord.sgnAut a * SpCoord.sgnAut a = 1
      rw [← pow_two]
      exact SpCoord.sgnAut_sq a
  · rintro (x | a)
    · exact card_fix_omPlusRefl hp hp2 x
    · exact SpCoord.card_fix_sgnAut hp hp2 a
  · rintro (⟨⟨⟨i, j⟩, hij⟩, b⟩ | a)
    · cases b
      · exact Subgroup.mem_map_of_mem _
          (OmNsRootGen.frameSwap_mem_pairBlock_false hBn hp hp2 hpq hdim h3 hC hij.ne)
      · exact Subgroup.mem_map_of_mem _
          (OmNsRootGen.signedSwap_mem_pairBlock_true hBn hp hp2 hpq hdim h3 hC hij.ne)
    · exact frameSignSwap_mem_gspFixPerp hC a
  · rintro (⟨⟨⟨i, j⟩, hij⟩, b⟩ | a)
    · obtain ⟨z, hzX, hz⟩ := exists_fixedPointFree_mem_image_fix_omPlusRefl hBn hp
        hC.toIsPlaneFrame htop τ hact (⟨(i, j), hij⟩, b)
      show CFSG.Assembly.IsComponentOf ((pairBlock Q e t i j b).map (omegaToGsp Q))
        (Subgroup.centralizer
          (((omegaToGsp Q).comp τ) '' {f | omPlusRefl p (⟨(i, j), hij⟩, b) f = f}))
      rw [MonoidHom.coe_comp, Set.image_comp]
      refine isComponentOf_map_omegaToGsp hzX hz ?_
      cases b
      · exact isComponentOf_pairBlock hBn hp hp2 hpq hC hij.ne hF4 false
          (mem_image_fix_swap τ e hτc hij.ne) (image_fix_swap_subset τ e hτc hij.ne)
      · exact isComponentOf_pairBlock hBn hp hp2 hpq hC hij.ne hF4 true
          (mem_image_fix_omPlusRefl_true τ e hτc hij) (image_fix_omPlusRefl_true_subset τ e hτc hij)
    · show CFSG.Assembly.IsComponentOf (gspFixPerp (QuadraticMap.polarBilin Q) (U a))
        (Subgroup.centralizer (((omegaToGsp Q).comp τ) '' {f | SpCoord.sgnAut a f = f}))
      refine isComponentOf_gspFixPerp_frame hBn hC.toIsPlaneFrame htop a (fun b hba => ?_)
        (image_fix_sgnAut_subset hp hp2 ((omegaToGsp Q).comp τ) (fun b => omegaToGsp Q (e b))
          fun b => by rw [MonoidHom.comp_apply, hτc b])
        (isQuasisimple_gspFixPerp hB hBn (hC.finrank_eq a) (hUn a) hF4)
      refine ⟨Pi.mulSingle b (ofAdd 1), SpCoord.sgnAut_mulSingle_of_ne hba _, ?_⟩
      rw [MonoidHom.comp_apply, hτc b]
  · rintro (⟨⟨⟨i, j⟩, hij⟩, b⟩ | a)
    · show p ∣ Nat.card ↥((pairBlock Q e t i j b).map (omegaToGsp Q))
      rw [Subgroup.card_map_of_injective (omegaToGsp_injective Q)]
      exact dvd_card_pairBlock hBn hp hp2 hpq hC hij.ne hF4 b
    · obtain ⟨g, hg, hord⟩ :=
        exists_orderOf_eq_mem_gspFixPerp hB hBn (hC.finrank_eq a) (hUn a) hp hpq
      show p ∣ Nat.card ↥(gspFixPerp (QuadraticMap.polarBilin Q) (U a))
      rw [← hord]
      exact Subgroup.orderOf_dvd_natCard _ hg
  · have hgenΩ : ∀ (x₀ : OmPlusIdx ℓ) (j : OmPlusIdx ℓ ⊕ Fin ℓ),
        (∀ x, x ≠ x₀ → Sum.inl x ≠ j) → (omegaToGsp Q).range ≤ ⨆ (i) (_ : i ≠ j), S i := by
      intro x₀ j hj
      rw [MonoidHom.range_eq_map, ← iSup_pairBlock_ne_eq_top hBn hp hp2 hpq hF4 h3 hC htop x₀,
        Subgroup.map_le_iff_le_comap]
      refine iSup₂_le fun x hx => ?_
      rw [← Subgroup.map_le_iff_le_comap]
      exact le_iSup₂_of_le (f := fun i (_ : i ≠ j) => S i) (Sum.inl x) (hj x hx) le_rfl
    have hgenS : ∀ (b : Fin ℓ) (j : OmPlusIdx ℓ ⊕ Fin ℓ), Sum.inr b ≠ j →
        gspFixPerp (QuadraticMap.polarBilin Q) (U b) ≤ ⨆ (i) (_ : i ≠ j), S i :=
      fun b j hb => le_iSup₂_of_le (f := fun i (_ : i ≠ j) => S i) (Sum.inr b) hb le_rfl
    obtain ⟨x₁⟩ := (inferInstance : Nonempty (OmPlusIdx ℓ))
    rintro (x₀ | a₀)
    · refine eq_top_iff.mpr ?_
      rw [← htopb ⟨0, by omega⟩]
      exact sup_le (hgenΩ x₀ _ fun x hx h => hx (Sum.inl_injective h))
        (hgenS _ _ Sum.inr_ne_inl)
    · obtain ⟨b, hb⟩ : ∃ b : Fin ℓ, b ≠ a₀ := by
        by_cases h0 : a₀.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 (by simp [← h])⟩
      refine eq_top_iff.mpr ?_
      rw [← htopb b]
      exact sup_le (hgenΩ x₁ _ fun x _ => Sum.inl_ne_inr)
        (hgenS b _ fun h => hb (Sum.inr_injective h))

theorem ggTorusRootGenAvoidKG_gsp {B : LinearMap.BilinForm F V} (hB : B.IsAlt)
    (hBn : B.Nondegenerate) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ Nat.card F + 1)
    (hF4 : 4 ≤ Nat.card F) {ℓ : ℕ} (hdim : Module.finrank F V = 2 * ℓ) (hℓ : 3 ≤ ℓ)
    (hinj : ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* Gsp B), Function.Surjective ψ →
      ψ.ker ≤ Subgroup.center L' → commutator L' = ⊤ → Function.Injective ψ)
    (hZ : Subgroup.center (Gsp B) = ⊥) (r : ℕ) :
    CFSG.StandardType.GGTorusRootGenAvoidKG p r (Gsp B)
      (Set.range (MulAut.conj : Gsp B →* MulAut (Gsp B))) := by
  have : Finite (Gsp B) := RealKGSpRoot.finite_gsp B
  exact ggTorusRootGenAvoidKG_of_scTorusModel hp hinj hZ (fun _ h => h)
    fun E hE _ _ hsc => ggTorusModelAt_gsp hB hBn hp hp2 hpq hF4 hdim hℓ hE hsc

end CFSG.StandardType.SpNsRootGen

end
