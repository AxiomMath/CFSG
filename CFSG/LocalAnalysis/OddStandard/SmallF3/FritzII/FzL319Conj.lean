module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzL319Spec
public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzL316P2
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Subgroup CFSG.GH74.GLS.Bg.TwoGroups
open scoped commutatorElement

variable {G : Type} [Group G]

noncomputable def fzConjAut {P : Subgroup G} (φ : ↥P ≃* FzUT) (g : G)
    (hg : g ∈ normalizer (P : Set G)) : MulAut FzUT where
  toFun x := φ ⟨g * ((φ.symm x : ↥P) : G) * g⁻¹, conj_mem_of_mem_normalizer' hg (φ.symm x).2⟩
  invFun x := φ ⟨g⁻¹ * ((φ.symm x : ↥P) : G) * g, conj_inv_mem_of_mem_normalizer hg (φ.symm x).2⟩
  left_inv x := by
    apply φ.symm.injective
    simp only [MulEquiv.symm_apply_apply, Subtype.coe_mk]
    apply Subtype.ext
    simp only
    group
  right_inv x := by
    apply φ.symm.injective
    simp only [MulEquiv.symm_apply_apply, Subtype.coe_mk]
    apply Subtype.ext
    simp only
    group
  map_mul' x y := by
    apply φ.symm.injective
    rw [map_mul]
    simp only [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul, MulEquiv.symm_apply_apply]
    group

theorem fzConjAut_coe {P : Subgroup G} (φ : ↥P ≃* FzUT) (g : G) (hg : g ∈ normalizer (P : Set G))
    (x : FzUT) :
    ((φ.symm ((fzConjAut φ g hg) x) : ↥P) : G) = g * ((φ.symm x : ↥P) : G) * g⁻¹ := by
  change ((φ.symm (φ ⟨g * ((φ.symm x : ↥P) : G) * g⁻¹,
      conj_mem_of_mem_normalizer' hg (φ.symm x).2⟩) : ↥P) : G) = g * ((φ.symm x : ↥P) : G) * g⁻¹
  rw [MulEquiv.symm_apply_apply]

structure Fz319Data (t tau lam rho : G) (Z E W Q R T P : Subgroup G) where
  str : FzStr t tau lam rho Z E W Q R T
  pf : FzPFacts t tau rho E W Q T P
  φ : ↥P ≃* FzUT
  rho_conj : ∀ p : ↥P, φ ⟨rho * p * rho⁻¹, pf.nrm_P_rho p p.2⟩ = fzRho0 (φ p)

namespace Fz319Data

variable {t tau lam rho : G} {Z E W Q R T P : Subgroup G}
  (D : Fz319Data t tau lam rho Z E W Q R T P)

include D

theorem t_mem : t ∈ T := D.str.RT (D.str.QR (D.str.WQ D.str.t_mem))

theorem tau_mem : tau ∈ T := D.str.RT D.str.tau_R

theorem lam_mem : lam ∈ T := D.str.lam_T

theorem nrm_of_mem {g : G} (hg : g ∈ T) : g ∈ normalizer (P : Set G) :=
  fzl_nrm_of_mem D.pf.nrm_P hg

theorem rho_nrm : rho ∈ normalizer (P : Set G) := fzl_rho_nrm D.pf.nrm_P_rho D.str.rho_ord

noncomputable def cT : MulAut FzUT := fzConjAut D.φ t (D.nrm_of_mem D.t_mem)

noncomputable def cS : MulAut FzUT := fzConjAut D.φ tau (D.nrm_of_mem D.tau_mem)

noncomputable def cL : MulAut FzUT := fzConjAut D.φ lam (D.nrm_of_mem D.lam_mem)

noncomputable def cR : MulAut FzUT := fzConjAut D.φ rho D.rho_nrm

theorem cT_coe (x : FzUT) :
    ((D.φ.symm ((D.cT) x) : ↥P) : G) = t * ((D.φ.symm x : ↥P) : G) * t⁻¹ :=
  fzConjAut_coe D.φ t _ x

theorem cS_coe (x : FzUT) :
    ((D.φ.symm ((D.cS) x) : ↥P) : G) = tau * ((D.φ.symm x : ↥P) : G) * tau⁻¹ :=
  fzConjAut_coe D.φ tau _ x

theorem cL_coe (x : FzUT) :
    ((D.φ.symm ((D.cL) x) : ↥P) : G) = lam * ((D.φ.symm x : ↥P) : G) * lam⁻¹ :=
  fzConjAut_coe D.φ lam _ x

theorem cR_coe (x : FzUT) :
    ((D.φ.symm ((D.cR) x) : ↥P) : G) = rho * ((D.φ.symm x : ↥P) : G) * rho⁻¹ :=
  fzConjAut_coe D.φ rho _ x

theorem cR_apply (x : FzUT) : (D.cR) x = fzRho0 x := by
  have h1 : (D.cR) x = D.φ ⟨rho * ((D.φ.symm x : ↥P) : G) * rho⁻¹,
      D.pf.nrm_P_rho (D.φ.symm x) (D.φ.symm x).2⟩ := by
    apply D.φ.symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [D.cR_coe]
  rw [h1, D.rho_conj (D.φ.symm x), D.φ.apply_symm_apply x]

end Fz319Data

end CFSG.OddStandard.SmallF3.FritzII
