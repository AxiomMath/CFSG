module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Reflection`

Lemmas about notions from `Mathlib.LinearAlgebra.Reflection` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem commute_smul_eq {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {x y : V} {f g : Module.Dual (ZMod p) V}
    (hfx : f x = 2) (hgy : g y = 2)
    (hcomm : Commute (Module.reflection hfx) (Module.reflection hgy)) (w : V) :
    (f y * g w) • x = (g x * f w) • y := by
  have hw := congrArg (fun T : V ≃ₗ[ZMod p] V => T w)
    ((commute_iff_eq (Module.reflection hfx) (Module.reflection hgy)).mp hcomm)
  simp only [mul_apply_eq_comp] at hw
  have hdiff : Module.reflection hfx (Module.reflection hgy w) -
        Module.reflection hgy (Module.reflection hfx w)
      = (f y * g w) • x - (g x * f w) • y := by
    simp only [Module.reflection_apply, map_sub, map_smul]
    module
  have hzero : Module.reflection hfx (Module.reflection hgy w) -
      Module.reflection hgy (Module.reflection hfx w) = 0 := sub_eq_zero.mpr hw
  rw [hdiff] at hzero
  exact sub_eq_zero.mp hzero

open Module in
lemma ggQ2xDg_conj_reflection {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (a : V ≃ₗ[K] V) {ψ : Dual K V} {cc : V} (h : ψ cc = 2) :
    a * Module.reflection h * a.symm =
      Module.reflection (show (ψ.comp (a.symm : V →ₗ[K] V)) (a cc) = 2 by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
        exact h) := by
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    Module.reflection_apply (a.symm w) h, Module.reflection_apply w]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]

lemma ggQ2xF1_conj_reflection {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (a : V ≃ₗ[ZMod 3] V) {ψ : Module.Dual (ZMod 3) V} {c : V} (h : ψ c = 2) :
    a * Module.reflection h * a.symm =
      Module.reflection (show (ψ.comp (a.symm : V →ₗ[ZMod 3] V)) (a c) = 2 by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
        exact h) := by
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    Module.reflection_apply (a.symm w) h, Module.reflection_apply w]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]

lemma ggQ2xKDb_reflection_ne_one {U : Type} [AddCommGroup U] [Module (ZMod 3) U]
    (c : U) (f : Module.Dual (ZMod 3) U) (hf : f c = 2) : Module.reflection hf ≠ 1 := by
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf
    exact (by decide : (2 : ZMod 3) ≠ 0) hf.symm
  intro h1
  have h2 : Module.reflection hf c = c := by rw [h1]; rfl
  rw [Module.reflection_apply, hf] at h2
  have h3 : (2 : ZMod 3) • c = 0 := sub_eq_self.mp h2
  exact hc ((smul_eq_zero.mp h3).resolve_left (by decide))

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

theorem reflection_congr {a : U} {φ : Module.Dual (ZMod p) U} {h₁ h₂ : φ a = 2} :
    Module.reflection h₁ = Module.reflection h₂ := by
  ext v
  rw [Module.reflection_apply]

end

end CFSG

end

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem reflection_range_fin_three {r₁ r₂ t : U ≃ₗ[ZMod p] U} {u : Fin 3 → U}
    {φ : Fin 3 → Module.Dual (ZMod p) U} (hφ : ∀ i, φ i (u i) = 2)
    (hr₁ : r₁ = Module.reflection (hφ 0)) (hr₂ : r₂ = Module.reflection (hφ 1))
    (ht : t = Module.reflection (hφ 2)) :
    Set.range (fun i : Fin 3 => Module.reflection (hφ i)) = {r₁, r₂, t} := by
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (reflection_congr.trans hr₁.symm)
    · exact Or.inr (Or.inl (reflection_congr.trans hr₂.symm))
    · exact Or.inr (Or.inr (reflection_congr.trans ht.symm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, reflection_congr.trans hr₁.symm⟩
    · exact ⟨1, reflection_congr.trans hr₂.symm⟩
    · exact ⟨2, reflection_congr.trans ht.symm⟩

end CFSG.StandardType.ZS
