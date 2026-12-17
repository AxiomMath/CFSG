module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSInputs
import CFSG.LocalAnalysis.StandardType.ZS.MonomialBasic
import CFSG.Mathlib.Algebra.Group.Basic

public section

namespace CFSG.StandardType.QTwo

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

abbrev DVec (m : ℕ) : Type := Fin m → ZMod 3

noncomputable abbrev dBasis (m : ℕ) : Module.Basis (Fin m) (ZMod 3) (DVec m) :=
  Pi.basisFun (ZMod 3) (Fin m)

@[expose] noncomputable def dPerm (m : ℕ) (σ : Equiv.Perm (Fin m)) : DVec m ≃ₗ[ZMod 3] DVec m :=
  ZS.permMap 3 (dBasis m) σ

@[expose] noncomputable def dSign (m : ℕ) (a b : Fin m) : DVec m ≃ₗ[ZMod 3] DVec m :=
  ZS.diagMap 3 (dBasis m) (fun k => if k = a ∨ k = b then -1 else 1)

@[expose] noncomputable def dTau (m : ℕ) (ε : Bool) (a b : Fin m) : DVec m ≃ₗ[ZMod 3] DVec m :=
  dPerm m (Equiv.swap a b) * (if ε then dSign m a b else 1)

public lemma plh_dTau_false (m : ℕ) (a b : Fin m) :
    dTau m false a b = dPerm m (Equiv.swap a b) := by
  simp [dTau]

private lemma plh_dTau_true (m : ℕ) (a b : Fin m) :
    dTau m true a b = dPerm m (Equiv.swap a b) * dSign m a b := by
  simp [dTau]

theorem dPerm_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    dPerm m σ (dBasis m i) = dBasis m (σ i) := by
  rw [dPerm, HdRo7C.hdRo7CGenAux_permMap_apply]

theorem dPerm_mul (m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    dPerm m (σ * τ) = dPerm m σ * dPerm m τ := by
  simp only [dPerm]
  rw [ZS.permMap_mul]

theorem dPerm_one (m : ℕ) : dPerm m 1 = 1 := by
  refine (dBasis m).ext' fun i => ?_
  rw [dPerm_apply]
  simp

public lemma plh_dPerm_inv (m : ℕ) (ρ : Equiv.Perm (Fin m)) :
    (dPerm m ρ)⁻¹ = dPerm m ρ⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← dPerm_mul, mul_inv_cancel, dPerm_one]

theorem dSign_apply (m : ℕ) (a b i : Fin m) :
    dSign m a b (dBasis m i) =
      (if i = a ∨ i = b then (-1 : ZMod 3) else 1) • dBasis m i := by
  rw [dSign, ZS.wMon_diagMap_apply]
  by_cases h : i = a ∨ i = b <;> simp [h, Units.val_neg]

theorem dTau_apply_left (m : ℕ) (ε : Bool) {a b : Fin m} (_hab : a ≠ b) :
    dTau m ε a b (dBasis m a) = (if ε then (-1 : ZMod 3) else 1) • dBasis m b := by
  cases ε
  · rw [plh_dTau_false, dPerm_apply, Equiv.swap_apply_left]
    simp
  · rw [plh_dTau_true, mul_apply_eq_comp, dSign_apply, map_smul, dPerm_apply,
      Equiv.swap_apply_left]
    simp

theorem dTau_apply_right (m : ℕ) (ε : Bool) {a b : Fin m} (hab : a ≠ b) :
    dTau m ε a b (dBasis m b) = (if ε then (-1 : ZMod 3) else 1) • dBasis m a := by
  cases ε
  · rw [plh_dTau_false, dPerm_apply, Equiv.swap_apply_right]
    simp
  · rw [plh_dTau_true, mul_apply_eq_comp, dSign_apply, map_smul, dPerm_apply,
      Equiv.swap_apply_right]
    simp [hab.symm]

theorem dTau_apply_of_ne (m : ℕ) (ε : Bool) {a b i : Fin m} (hia : i ≠ a) (hib : i ≠ b) :
    dTau m ε a b (dBasis m i) = dBasis m i := by
  cases ε
  · rw [plh_dTau_false, dPerm_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
  · rw [plh_dTau_true, mul_apply_eq_comp, dSign_apply, map_smul, dPerm_apply,
      Equiv.swap_apply_of_ne_of_ne hia hib]
    simp [hia, hib]

theorem dTau_symm (m : ℕ) (ε : Bool) (a b : Fin m) : dTau m ε a b = dTau m ε b a := by
  by_cases hab : a = b
  · subst hab
    rfl
  · refine (dBasis m).ext' fun i => ?_
    by_cases hia : i = a
    · subst hia
      rw [dTau_apply_left m ε hab, dTau_apply_right m ε (Ne.symm hab)]
    · by_cases hib : i = b
      · subst hib
        rw [dTau_apply_right m ε hab, dTau_apply_left m ε (Ne.symm hab)]
      · rw [dTau_apply_of_ne m ε hia hib, dTau_apply_of_ne m ε hib hia]

private lemma plh_sign_comp (m : ℕ) (ρ : Equiv.Perm (Fin m)) (a b : Fin m) :
    (fun k => if k = a ∨ k = b then (-1 : (ZMod 3)ˣ) else 1) ∘ ρ.symm =
      fun k => if k = ρ a ∨ k = ρ b then (-1 : (ZMod 3)ˣ) else 1 := by
  funext k
  have hiff : ρ.symm k = a ∨ ρ.symm k = b ↔ k = ρ a ∨ k = ρ b := by
    constructor
    · rintro (h | h)
      · exact Or.inl ((Equiv.apply_symm_apply ρ k).symm.trans (congrArg ρ h))
      · exact Or.inr ((Equiv.apply_symm_apply ρ k).symm.trans (congrArg ρ h))
    · rintro (h | h)
      · exact Or.inl ((congrArg ρ.symm h).trans (Equiv.symm_apply_apply ρ a))
      · exact Or.inr ((congrArg ρ.symm h).trans (Equiv.symm_apply_apply ρ b))
  simp only [Function.comp_apply]
  by_cases h : ρ.symm k = a ∨ ρ.symm k = b
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mpr hh))]

private lemma plh_dPerm_conj_swap (m : ℕ) (ρ : Equiv.Perm (Fin m)) (a b : Fin m) :
    dPerm m ρ * dPerm m (Equiv.swap a b) * (dPerm m ρ)⁻¹ =
      dPerm m (Equiv.swap (ρ a) (ρ b)) := by
  rw [plh_dPerm_inv, ← dPerm_mul, ← dPerm_mul, ← Equiv.swap_apply_apply ρ a b]

private lemma plh_dSign_conj (m : ℕ) (ρ : Equiv.Perm (Fin m)) (a b : Fin m) :
    dPerm m ρ * dSign m a b * (dPerm m ρ)⁻¹ = dSign m (ρ a) (ρ b) := by
  rw [dPerm, dSign, dSign, ZS.permMap_mul_diagMap_mul_inv]
  exact congrArg (fun d => ZS.diagMap 3 (dBasis m) d) (plh_sign_comp m ρ a b)

theorem dPerm_conj_dTau (m : ℕ) (ρ : Equiv.Perm (Fin m)) (ε : Bool) (a b : Fin m) :
    dPerm m ρ * dTau m ε a b * (dPerm m ρ)⁻¹ = dTau m ε (ρ a) (ρ b) := by
  cases ε
  · simp only [plh_dTau_false]
    rw [plh_dPerm_conj_swap]
  · simp only [plh_dTau_true]
    rw [← CFSG.conj_mul_conj_inv, plh_dPerm_conj_swap, plh_dSign_conj]

end CFSG.StandardType.QTwo

end

namespace CFSG.StandardType.QTwo

public theorem qtwoDB32_smul_basis_inj {m : ℕ} {c c' : ZMod 3} {i j : Fin m}
    (hc : c ≠ 0) (h : c • dBasis m i = c' • dBasis m j) : i = j := by
  by_contra hne
  have hval := congrFun h i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hval
  simp only [dBasis, Pi.basisFun_apply] at hval
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, mul_one] at hval
  exact hc hval

end CFSG.StandardType.QTwo

namespace CFSG.StandardType.QTwo

public theorem qtwoDB15_dSign_single {m : ℕ} {a b c : Fin m} (hca : c ≠ a) (hcb : c ≠ b) :
    dSign m a b (Pi.single c (1 : ZMod 3)) = Pi.single c (1 : ZMod 3) := by
  have hsingle : Pi.single c (1 : ZMod 3) = dBasis m c :=
    (Pi.basisFun_apply (ZMod 3) (Fin m) c).symm
  have hnot : ¬ (c = a ∨ c = b) := by tauto
  have hfix : dSign m a b (dBasis m c) = dBasis m c := by
    rw [dSign_apply, ite_eq_right hnot, one_smul]
  rw [hsingle]
  exact hfix

end CFSG.StandardType.QTwo

namespace CFSG.StandardType.QTwo
open CFSG.StandardType
variable {m : ℕ}

public lemma p9uRMAP_dPerm_eval (σ : Equiv.Perm (Fin m)) (v : DVec m) (i : Fin m) :
    dPerm m σ v i = v (σ.symm i) := by
  have hlin : (LinearMap.proj i).comp (dPerm m σ : DVec m →ₗ[ZMod 3] DVec m) =
      LinearMap.proj (σ.symm i) := by
    refine (dBasis m).ext fun k => ?_
    change (dPerm m σ (dBasis m k)) i = (dBasis m k) (σ.symm i)
    rw [dPerm_apply]
    simp only [dBasis, Pi.basisFun_apply]
    by_cases h : σ k = i
    · have hk : σ.symm i = k := by rw [← h, Equiv.symm_apply_apply]
      rw [h, hk, Pi.single_eq_same, Pi.single_eq_same]
    · have hk : σ.symm i ≠ k := fun hh => h (by rw [← hh]; exact Equiv.apply_symm_apply σ i)
      rw [Pi.single_eq_of_ne (show i ≠ σ k from fun hh => h hh.symm),
        Pi.single_eq_of_ne hk]
  have := congrArg (fun f : DVec m →ₗ[ZMod 3] ZMod 3 => f v) hlin
  simpa [LinearMap.comp_apply, LinearMap.proj_apply] using this

end CFSG.StandardType.QTwo

namespace CFSG.StandardType.QTwo

public theorem qtwoDB32_dPerm_eval (m : ℕ) (σ : Equiv.Perm (Fin m)) (v : DVec m) (i : Fin m) :
    dPerm m σ v i = v (σ.symm i) := by
  have hlin : (LinearMap.proj i).comp (dPerm m σ : DVec m →ₗ[ZMod 3] DVec m) =
      LinearMap.proj (σ.symm i) := by
    refine (dBasis m).ext fun k => ?_
    change (dPerm m σ (dBasis m k)) i = (dBasis m k) (σ.symm i)
    rw [dPerm_apply]
    simp only [dBasis, Pi.basisFun_apply]
    by_cases h : σ k = i
    · have hk : σ.symm i = k := by rw [← h, Equiv.symm_apply_apply]
      rw [h, hk, Pi.single_eq_same, Pi.single_eq_same]
    · have hk : σ.symm i ≠ k := fun hh => h (by rw [← hh]; exact Equiv.apply_symm_apply σ i)
      rw [Pi.single_eq_of_ne (show i ≠ σ k from fun hh => h hh.symm),
        Pi.single_eq_of_ne hk]
  have := congrArg (fun f : DVec m →ₗ[ZMod 3] ZMod 3 => f v) hlin
  simpa [LinearMap.comp_apply, LinearMap.proj_apply] using this

end CFSG.StandardType.QTwo

namespace CFSG.StandardType.QTwo.Sl

public theorem dBasis_apply (m : ℕ) (j i : Fin m) : dBasis m j i = if i = j then 1 else 0 := by
  simp [dBasis, Pi.single_apply]

end CFSG.StandardType.QTwo.Sl

namespace CFSG.StandardType.QTwo
open CFSG.StandardType
variable {m : ℕ}

public theorem qtwoDRMStab_dPerm_const (σ : Equiv.Perm (Fin m)) (c : ZMod 3) :
    dPerm m σ (fun _ => c) = fun _ => c := by
  funext j
  rw [p9uRMAP_dPerm_eval]

end CFSG.StandardType.QTwo
