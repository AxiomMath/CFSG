module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.QuadraticForm.Radical`

Lemmas about notions from `Mathlib.LinearAlgebra.QuadraticForm.Radical` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open QuadraticMap in
theorem aux_radical_restrict_polar {V : Type} [AddCommGroup V]
    [Module (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V} {W : Submodule (ZMod 3) V} {x : W}
    (hx : x ∈ (Q.restrict W).radical) (y : W) : polar Q (x : V) (y : V) = 0 := by
  have hx1 : Q (x : V) = 0 := (QuadraticMap.mem_radical_iff'.mp hx).1
  have hkey : Q ((x : V) + (y : V)) = Q (y : V) :=
    (QuadraticMap.mem_radical_iff'.mp hx).2 y
  rw [QuadraticMap.map_add Q (x : V) (y : V), hx1, zero_add] at hkey
  have h : Q (y : V) + polar Q (x : V) (y : V) = Q (y : V) + 0 := by rw [hkey, add_zero]
  exact add_left_cancel h

lemma nsPerp_restrict_nondegenerate_isotropic_pair
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    {Q : QuadraticForm (ZMod 3) V} {xV y : V}
    (hxx : Q xV = 0) (hxy : QuadraticMap.polar Q xV y ≠ 0) :
    (Q.restrict (Submodule.span (ZMod 3) ({xV, y} : Set V))).Nondegenerate := by
  have : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
  set W : Submodule (ZMod 3) V := Submodule.span (ZMod 3) ({xV, y} : Set V)
  have hB : LinearMap.BilinForm.IsSymm (QuadraticMap.polarBilin Q) :=
    QuadraticMap.isSymm_polarBilin Q
  have hBx : QuadraticMap.polarBilin Q xV xV = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hxx]
    simp
  have hBxy : QuadraticMap.polarBilin Q xV y ≠ 0 := by
    rwa [QuadraticMap.polarBilin_apply_apply]
  have hByx : QuadraticMap.polarBilin Q y xV ≠ 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
    exact hBxy
  refine (QuadraticMap.nondegenerate_polar_iff (Q := Q.restrict W)).mp ?_
  rw [QuadraticMap.polarBilin_restrict]
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (B := (QuadraticMap.polarBilin Q).domRestrict₁₂ W W) ?_).mpr ?_
  · exact hB.isRefl.domRestrict W
  · intro w hw
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp w.2
    have hxW : xV ∈ W := Submodule.subset_span (by simp)
    have hyW : y ∈ W := Submodule.subset_span (by simp)
    have hwx : QuadraticMap.polarBilin Q (w : V) xV = 0 := by
      have := hw ⟨xV, hxW⟩
      simpa [LinearMap.domRestrict₁₂_apply] using this
    have hwy : QuadraticMap.polarBilin Q (w : V) y = 0 := by
      have := hw ⟨y, hyW⟩
      simpa [LinearMap.domRestrict₁₂_apply] using this
    have hb0 : b = 0 := by
      have h := hwx
      rw [← hab] at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hBx,
        smul_zero, zero_add] at h
      rcases smul_eq_zero.mp h with hb | hyx
      · exact hb
      · exact absurd hyx hByx
    have ha0 : a = 0 := by
      have h := hwy
      rw [← hab, hb0] at h
      simp only [zero_smul, add_zero, map_smul, LinearMap.smul_apply] at h
      rcases smul_eq_zero.mp h with ha | hxy'
      · exact ha
      · exact absurd hxy' hBxy
    refine Subtype.ext ?_
    simp [← hab, ha0, hb0]

end CFSG
