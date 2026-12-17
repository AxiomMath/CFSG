module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.NbrPOmegaMinusLeafCore
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_10

public section

namespace CFSG.StandardType.ClassicalPosition.NbrLeaf

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Assembly.LowTwoRank CFSG.StandardType CFSG.StandardType.S2MathFi1035Pos
  CFSG.StandardType.ClassicalPosition

open scoped commutatorElement

local notation "Ix" n:max => (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2)
local notation "Mx" n:max f:max => Matrix (Ix n) (Ix n) (GaloisField 2 f)
set_option quotPrecheck false in
local notation "UK" n:max f:max => (ggU .POmegaMinus n f).K
set_option quotPrecheck false in
local notation "ρm" n:max f:max => Spin.spinMatrix
  (Spin.quadMinus n (GaloisField 2 f) (minusCoeffs 2 f).1 (minusCoeffs 2 f).2)
set_option quotPrecheck false in
local notation "Gm" n:max f:max => LinearMap.toMatrix₂' (GaloisField 2 f) (QuadraticMap.polarBilin
  (Spin.quadMinus n (GaloisField 2 f) (minusCoeffs 2 f).1 (minusCoeffs 2 f).2))
local notation "AdS" f:max S:max => Algebra.adjoin (GaloisField 2 f) (Units.val '' S)
local notation "Fadj" n:max f:max e:max => formAdj (RingHom.id (GaloisField 2 f)) (Gm n f) e
local notation "BlkC" n:max f:max S:max ε:max =>
  (glBlockCentralizer (ρm n f) S ε : Subgroup (UK n f))
local notation "rk" f:max e:max =>
  Module.finrank (GaloisField 2 f) (LinearMap.range (Matrix.toLin' e))


theorem nbrpmmx_plus_four (n f : ℕ) (_hf : 1 ≤ f) (ι : (ggU .PSL 2 f).K →* UK n f)
    (hιcent : ∀ y, ι y ∈ Subgroup.center (UK n f) → y ∈ Subgroup.center (ggU .PSL 2 f).K)
    (β : Fin (ggU .PSL 2 f).D.rank → ℤ) (hβ : β ∈ (ggU .PSL 2 f).D.roots)
    (u : (ggU .PSL 2 f).K) (J' : Subgroup (UK n f)) (hperf : commutator ↥J' = ⊤)
    (hJι : J' ≤ ι.range)
    (hR : (((ggU .PSL 2 f).D.rootGroup β).map (MulAut.conj u).toMonoidHom).map ι ≤ J') :
    ι.range ≤ J' := by
  classical
  let H : Subgroup (ggU .PSL 2 f).K := J'.comap ι
  have hHdef : H = J'.comap ι := rfl
  have hmap : H.map ι = J' := by
    rw [hHdef, Subgroup.map_comap_eq, inf_eq_right.mpr hJι]
  have hcenter : Subgroup.center ((ggU .PSL 2 f).K) = ⊥ := by
    change Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f)) = ⊥
    exact center_sl_eq_bot (GaloisField 2 f)
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro y hy
    have hyc : y ∈ Subgroup.center ((ggU .PSL 2 f).K) :=
      hιcent y (by rw [hy]; exact Subgroup.one_mem _)
    rw [hcenter] at hyc
    exact Subgroup.mem_bot.mp hyc
  have hHperf : commutator ↥H = ⊤ := by
    have e : ↥H ≃* ↥(H.map ι) := Subgroup.equivMapOfInjective H ι hιinj
    have : Group.IsPerfect ↥(H.map ι) := by
      rw [hmap]
      exact ⟨hperf⟩
    have : Group.IsPerfect ↥H :=
      Group.IsPerfect.ofSurjective (f := (e.symm : ↥(H.map ι) →* ↥H))
        (EquivLike.surjective e.symm)
    exact Group.IsPerfect.commutator_eq_top (G := ↥H)
  have key : H = ⊤ := by
    let u' : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f) := u
    have hβ' :=
      CFSG.Timmesfeld.ARS.CaseOA.eq_or_eq_neg_of_mem_roots_SL2 (F := GaloisField 2 f) hβ
    rcases hβ' with hβpos | hβneg
    · have hU : ∀ x ∈ CFSG.Quasithin.SL2Sylow.stdSylow (GaloisField 2 f),
          u' * x * u'⁻¹ ∈ H := by
        intro x hx
        have hxU : x ∈ CFSG.Timmesfeld.upperUnipotent (GaloisField 2 f) := by
          rwa [← nbrpmmx_stdSylow_eq_upperUnipotent]
        have hroot : x ∈ (ggU .PSL 2 f).D.rootGroup β := by
          have hsingle : (ggU .PSL 2 f).D.rootGroup β =
              CFSG.Timmesfeld.upperUnipotent (GaloisField 2 f) := by
            rw [hβpos]
            exact CFSG.Timmesfeld.ARS.CaseOA.rootGroup_SL2_single (GaloisField 2 f)
          rw [hsingle]
          exact hxU
        have hx' : u' * x * u'⁻¹ ∈ ((ggU .PSL 2 f).D.rootGroup β).map
            (MulAut.conj u).toMonoidHom := Subgroup.mem_map.mpr ⟨x, hroot, rfl⟩
        exact Subgroup.mem_comap.mpr (hR (Subgroup.mem_map.mpr ⟨_, hx', rfl⟩))
      exact nbrpmmx_eq_top_of_conj_stdSylow_le (A := H) hHperf u' hU
    · let w : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f) :=
        CFSG.Timmesfeld.ARS.NaturalModule.weylElt (GaloisField 2 f)
      have hw : w⁻¹ = w :=
        inv_eq_of_mul_eq_one_right CFSG.Timmesfeld.ARS.NaturalModule.weylElt_mul_self
      have hU : ∀ x ∈ CFSG.Quasithin.SL2Sylow.stdSylow (GaloisField 2 f),
          (u' * w) * x * (u' * w)⁻¹ ∈ H := by
        intro x hx
        have hxU : x ∈ CFSG.Timmesfeld.upperUnipotent (GaloisField 2 f) := by
          rwa [← nbrpmmx_stdSylow_eq_upperUnipotent]
        obtain ⟨t, rfl⟩ :=
          (CFSG.Timmesfeld.RankOne.mem_upperUnipotent_iff (GaloisField 2 f)).mp hxU
        have hlow : CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t ∈
            CFSG.Timmesfeld.lowerUnipotent (GaloisField 2 f) :=
          (CFSG.Timmesfeld.RankOne.mem_lowerUnipotent_iff (GaloisField 2 f)).mpr ⟨t, rfl⟩
        have hroot : CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t ∈
            (ggU .PSL 2 f).D.rootGroup β := by
          have hsingle : (ggU .PSL 2 f).D.rootGroup β =
              CFSG.Timmesfeld.lowerUnipotent (GaloisField 2 f) := by
            rw [hβneg]
            exact CFSG.Timmesfeld.ARS.CaseOA.rootGroup_SL2_neg_single (GaloisField 2 f)
          rw [hsingle]
          exact hlow
        have hx' : u' * CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t * u'⁻¹ ∈
            ((ggU .PSL 2 f).D.rootGroup β).map (MulAut.conj u).toMonoidHom :=
          Subgroup.mem_map.mpr ⟨_, hroot, rfl⟩
        have hmem : u' * CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t * u'⁻¹ ∈ H :=
          Subgroup.mem_comap.mpr (hR (Subgroup.mem_map.mpr ⟨_, hx', rfl⟩))
        have heq : (u' * w) * CFSG.Timmesfeld.RankOne.upperElt (GaloisField 2 f) t *
              (u' * w)⁻¹
            = u' * CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t * u'⁻¹ := by
          calc (u' * w) * CFSG.Timmesfeld.RankOne.upperElt (GaloisField 2 f) t * (u' * w)⁻¹
              = u' * (w * CFSG.Timmesfeld.RankOne.upperElt (GaloisField 2 f) t * w) *
                  u'⁻¹ := by
                rw [mul_inv_rev, hw]; group
            _ = u' * CFSG.Timmesfeld.RankOne.lowerElt (GaloisField 2 f) t * u'⁻¹ := by
                rw [CFSG.Timmesfeld.ARS.NaturalModule.weylElt_mul_upperElt_mul_weylElt t]
        rw [heq]
        exact hmem
      exact nbrpmmx_eq_top_of_conj_stdSylow_le (A := H) hHperf (u' * w) hU
  have hJ : J' = ι.range := by
    rw [← hmap, key, MonoidHom.range_eq_map]
  exact ge_of_eq hJ

end CFSG.StandardType.ClassicalPosition.NbrLeaf
