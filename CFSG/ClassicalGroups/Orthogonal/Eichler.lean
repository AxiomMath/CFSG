module

public import CFSG.ClassicalGroups.Orthogonal.Basic
import CFSG.Shared.Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

public section

namespace CFSG.ClassicalGroups.Orthogonal

open QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

@[expose] def eichlerLin (u w : V) : V →ₗ[K] V where
  toFun x := x + polar Q x u • w - (polar Q x w + Q w * polar Q x u) • u
  map_add' x y := by
    simp only [polar_add_left, add_smul, mul_add]
    abel
  map_smul' c x := by
    simp only [polar_smul_left, smul_eq_mul, RingHom.id_apply]
    module

theorem eichlerLin_apply (u w x : V) :
    eichlerLin Q u w x = x + polar Q x u • w - (polar Q x w + Q w * polar Q x u) • u :=
  rfl

theorem eichlerLin_zero_right (u x : V) : eichlerLin Q u 0 x = x := by
  simp [eichlerLin_apply]

variable {Q} in
theorem eichlerLin_comp {u v w : V} (hu : Q u = 0) (hv : polar Q u v = 0)
    (hw : polar Q u w = 0) (x : V) :
    eichlerLin Q u v (eichlerLin Q u w x) = eichlerLin Q u (v + w) x := by
  have huu : polar Q u u = 0 := polar_self_eq_zero hu
  have hwu : polar Q w u = 0 := by rw [polar_comm, hw]
  simp only [eichlerLin_apply, polar_add_left, polar_sub_left, polar_smul_left, smul_eq_mul,
    hwu, huu, hv, mul_zero, sub_zero, add_zero]
  rw [QuadraticMap.map_add Q v w, polar_add_right, polar_comm Q w v]
  module

variable {Q} in
theorem map_eichlerLin {u w : V} (hu : Q u = 0) (hw : polar Q u w = 0) (x : V) :
    Q (eichlerLin Q u w x) = Q x := by
  have hwu : polar Q w u = 0 := by rw [polar_comm, hw]
  rw [eichlerLin_apply, sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q,
    QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, hu]
  simp only [polar_add_left, polar_smul_left, polar_smul_right, smul_eq_mul, hwu]
  ring

noncomputable def eichler (u w : V) : V ≃ₗ[K] V :=
  open scoped Classical in
  if h : Q u = 0 ∧ polar Q u w = 0 then
    LinearEquiv.ofLinearMap (eichlerLin Q u w) (eichlerLin Q u (-w))
      (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, eichlerLin_comp h.1 h.2 (by rw [polar_neg_right, h.2, neg_zero]),
          add_neg_cancel, eichlerLin_zero_right, LinearMap.id_apply])
      (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, eichlerLin_comp h.1 (by rw [polar_neg_right, h.2, neg_zero]) h.2,
          neg_add_cancel, eichlerLin_zero_right, LinearMap.id_apply])
  else 1

variable {Q}

theorem eichler_apply {u w : V} (hu : Q u = 0) (hw : polar Q u w = 0) (x : V) :
    eichler Q u w x = x + polar Q x u • w - (polar Q x w + Q w * polar Q x u) • u := by
  rw [eichler, dite_eq_left ⟨hu, hw⟩]
  rfl

theorem eichler_of_not {u w : V} (h : ¬(Q u = 0 ∧ polar Q u w = 0)) : eichler Q u w = 1 := by
  rw [eichler, dite_eq_right h]

theorem eichler_of_map_ne_zero {u : V} (hu : Q u ≠ 0) (w : V) : eichler Q u w = 1 :=
  eichler_of_not fun h => hu h.1

theorem eichler_of_polar_ne_zero {u w : V} (hw : polar Q u w ≠ 0) : eichler Q u w = 1 :=
  eichler_of_not fun h => hw h.2

variable (Q) in
theorem eichler_zero_right (u : V) : eichler Q u 0 = 1 := by
  by_cases hu : Q u = 0
  · exact LinearEquiv.ext fun x => by
      rw [eichler_apply hu (polar_zero_right Q u)]
      simp
  · exact eichler_of_map_ne_zero hu 0

variable (Q) in
theorem eichler_zero_left (w : V) : eichler Q 0 w = 1 :=
  LinearEquiv.ext fun x => by
    rw [eichler_apply (QuadraticMap.map_zero Q) (polar_zero_left Q w)]
    simp

variable (Q) in
theorem eichler_mem_orthogonalGroup (u w : V) :
    eichler Q u w ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · refine TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x => ?_
    rw [eichler_apply h.1 h.2]
    exact map_eichlerLin h.1 h.2 x
  · rw [eichler_of_not h]
    exact Subgroup.one_mem _

theorem eichler_mul {u v w : V} (hv : polar Q u v = 0) (hw : polar Q u w = 0) :
    eichler Q u v * eichler Q u w = eichler Q u (v + w) := by
  by_cases hu : Q u = 0
  · have hvw : polar Q u (v + w) = 0 := by rw [polar_add_right, hv, hw, add_zero]
    exact LinearEquiv.ext fun x => by
      rw [mul_apply_eq_comp, eichler_apply hu hv, eichler_apply hu hw, eichler_apply hu hvw]
      exact eichlerLin_comp hu hv hw x
  · rw [eichler_of_map_ne_zero hu, eichler_of_map_ne_zero hu, eichler_of_map_ne_zero hu, mul_one]

theorem eichler_inv {u w : V} (hw : polar Q u w = 0) :
    (eichler Q u w)⁻¹ = eichler Q u (-w) := by
  rw [inv_eq_iff_mul_eq_one, eichler_mul hw (by rw [polar_neg_right, hw, neg_zero]),
    add_neg_cancel, eichler_zero_right]

theorem eichler_apply_self (u w : V) : eichler Q u w u = u := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · rw [eichler_apply h.1 h.2, polar_self_eq_zero h.1, h.2]
    simp
  · rw [eichler_of_not h]
    rfl

theorem eichler_apply_smul_self (u w : V) (c : K) : eichler Q u w (c • u) = c • u := by
  rw [map_smul, eichler_apply_self]

theorem eichler_apply_of_polar_eq_zero {u w x : V} (hxu : polar Q x u = 0)
    (hxw : polar Q x w = 0) : eichler Q u w x = x := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · rw [eichler_apply h.1 h.2, hxu, hxw]
    simp
  · rw [eichler_of_not h]
    rfl

theorem eichler_apply_eq_add (u w x : V) :
    ∃ a b : K, eichler Q u w x = x + a • w + b • u := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · refine ⟨polar Q x u, -(polar Q x w + Q w * polar Q x u), ?_⟩
    rw [eichler_apply h.1 h.2, neg_smul, sub_eq_add_neg]
  · exact ⟨0, 0, by rw [eichler_of_not h]; simp⟩

theorem eichler_conj {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    (u w : V) : g * eichler Q u w * g⁻¹ = eichler Q (g u) (g w) := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · have hgu : Q (g u) = 0 := by rw [map_of_mem hg, h.1]
    have hgw : polar Q (g u) (g w) = 0 := by rw [polar_map_of_mem hg, h.2]
    refine LinearEquiv.ext fun x => ?_
    have hx : ∀ y, polar Q (g⁻¹ x) y = polar Q x (g y) := fun y => by
      rw [← polar_map_of_mem hg, LinearEquiv.apply_inv_apply']
    rw [mul_apply_eq_comp, mul_apply_eq_comp, eichler_apply h.1 h.2, eichler_apply hgu hgw,
      map_sub, map_add, map_smul, map_smul, LinearEquiv.apply_inv_apply', hx, hx, map_of_mem hg]
  · have h' : ¬(Q (g u) = 0 ∧ polar Q (g u) (g w) = 0) := by
      rwa [map_of_mem hg, polar_map_of_mem hg]
    rw [eichler_of_not h, eichler_of_not h', mul_one, mul_inv_cancel]

theorem eichler_add_smul_self {u : V} (hu : Q u = 0) (w : V) (c : K) :
    eichler Q u (w + c • u) = eichler Q u w := by
  have hpol : polar Q u (w + c • u) = polar Q u w := by
    rw [polar_add_right, polar_smul_right_eq, polar_self_eq_zero hu, mul_zero, add_zero]
  by_cases hw : polar Q u w = 0
  · refine LinearEquiv.ext fun x => ?_
    rw [eichler_apply hu (hpol.trans hw), eichler_apply hu hw]
    have hQ : Q (w + c • u) = Q w := by
      rw [QuadraticMap.map_add Q, map_smul_eq_sq, hu, polar_smul_right_eq, polar_comm, hw]
      ring
    rw [hQ, polar_add_right, polar_smul_right_eq]
    module
  · rw [eichler_of_polar_ne_zero hw, eichler_of_polar_ne_zero (by rwa [hpol])]

theorem eichler_smul_left (c : K) (u w : V) : eichler Q (c • u) w = eichler Q u (c • w) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul, eichler_zero_left, eichler_zero_right]
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · have h1 : Q (c • u) = 0 := by rw [map_smul_eq_sq, h.1, mul_zero]
    have h2 : polar Q (c • u) w = 0 := by rw [polar_smul_left_eq, h.2, mul_zero]
    have h3 : polar Q u (c • w) = 0 := by rw [polar_smul_right_eq, h.2, mul_zero]
    refine LinearEquiv.ext fun x => ?_
    rw [eichler_apply h1 h2, eichler_apply h.1 h3, polar_smul_right_eq, polar_smul_right_eq,
      map_smul_eq_sq]
    module
  · have h' : ¬(Q (c • u) = 0 ∧ polar Q (c • u) w = 0) := by
      rwa [map_smul_eq_sq, polar_smul_left_eq, mul_eq_zero, mul_eq_zero,
        or_iff_right (pow_ne_zero 2 hc), or_iff_right hc]
    have h'' : ¬(Q u = 0 ∧ polar Q u (c • w) = 0) := by
      rwa [polar_smul_right_eq, mul_eq_zero, or_iff_right hc]
    rw [eichler_of_not h', eichler_of_not h'']

theorem eichler_apply_eq_of_polar_eq {u x y : V} (hu : Q u = 0) (hxy : Q x = Q y) {t : K}
    (hx : polar Q u x = t) (hy : polar Q u y = t) (ht : t ≠ 0) :
    eichler Q u (t⁻¹ • (y - x)) x = y := by
  have hw : polar Q u (t⁻¹ • (y - x)) = 0 := by
    rw [polar_smul_right_eq, polar_sub_right, hx, hy, sub_self, mul_zero]
  rw [eichler_apply hu hw, polar_comm Q x u, hx, polar_smul_right_eq, polar_sub_right,
    map_smul_eq_sq, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hQ : Q (y - x) = 2 * Q x - polar Q x y := by
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, polar_neg_right, ← hxy,
      polar_comm]
    ring
  rw [hQ, HardMathSupport.Solomon.Coordinator.LBID4.polar_self_eq]
  have : t⁻¹ * (polar Q x y - 2 * Q x) + t⁻¹ ^ 2 * (2 * Q x - polar Q x y) * t = 0 := by
    field_simp
    ring
  rw [this, zero_smul, sub_zero]
  abel

variable (Q) in
@[expose] def elementaryGroup : Subgroup (V ≃ₗ[K] V) :=
  Subgroup.closure {g | ∃ u w, Q u = 0 ∧ polar Q u w = 0 ∧ eichler Q u w = g}

variable (Q) in
theorem eichler_mem_elementaryGroup (u w : V) : eichler Q u w ∈ elementaryGroup Q := by
  by_cases h : Q u = 0 ∧ polar Q u w = 0
  · exact Subgroup.subset_closure ⟨u, w, h.1, h.2, rfl⟩
  · rw [eichler_of_not h]
    exact Subgroup.one_mem _

variable (Q) in
theorem elementaryGroup_le_orthogonalGroup :
    elementaryGroup Q ≤ TauCeti.QuadraticMap.orthogonalGroup Q := by
  rw [elementaryGroup, Subgroup.closure_le]
  rintro _ ⟨u, w, -, -, rfl⟩
  exact eichler_mem_orthogonalGroup Q u w

theorem elementaryGroup_le_of_eichler_mem {H : Subgroup (V ≃ₗ[K] V)}
    (hH : ∀ u w, Q u = 0 → polar Q u w = 0 → eichler Q u w ∈ H) : elementaryGroup Q ≤ H := by
  rw [elementaryGroup, Subgroup.closure_le]
  rintro _ ⟨u, w, hu, hw, rfl⟩
  exact hH u w hu hw

theorem conj_mem_elementaryGroup {g : V ≃ₗ[K] V}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) {x : V ≃ₗ[K] V}
    (hx : x ∈ elementaryGroup Q) : g * x * g⁻¹ ∈ elementaryGroup Q := by
  have hle : elementaryGroup Q ≤ (elementaryGroup Q).comap (MulAut.conj g).toMonoidHom := by
    apply elementaryGroup_le_of_eichler_mem
    intro u w _ _
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, eichler_conj hg]
    exact eichler_mem_elementaryGroup Q _ _
  exact hle hx

variable (Q) in
theorem elementaryGroup_subgroupOf_normal :
    ((elementaryGroup Q).subgroupOf (TauCeti.QuadraticMap.orthogonalGroup Q)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (elementaryGroup_le_orthogonalGroup Q)]
  intro h k hh hk
  exact conj_mem_elementaryGroup hk hh

variable (Q) in
def rootGroup (u : V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∃ w, polar Q u w = 0 ∧ eichler Q u w = g}
  one_mem' := ⟨0, polar_zero_right Q u, eichler_zero_right Q u⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, by rw [polar_add_right, hv, hw, add_zero], (eichler_mul hv hw).symm⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨-w, by rw [polar_neg_right, hw, neg_zero], (eichler_inv hw).symm⟩

theorem mem_rootGroup {u : V} {g : V ≃ₗ[K] V} :
    g ∈ rootGroup Q u ↔ ∃ w, polar Q u w = 0 ∧ eichler Q u w = g :=
  Iff.rfl

theorem eichler_mem_rootGroup {u w : V} (hw : polar Q u w = 0) : eichler Q u w ∈ rootGroup Q u :=
  ⟨w, hw, rfl⟩

variable (Q) in
theorem rootGroup_le_elementaryGroup (u : V) : rootGroup Q u ≤ elementaryGroup Q := by
  rintro _ ⟨w, -, rfl⟩
  exact eichler_mem_elementaryGroup Q u w

theorem rootGroup_commute {u : V} {a b : V ≃ₗ[K] V} (ha : a ∈ rootGroup Q u)
    (hb : b ∈ rootGroup Q u) : a * b = b * a := by
  obtain ⟨v, hv, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  rw [eichler_mul hv hw, eichler_mul hw hv, add_comm]

theorem conj_mem_rootGroup {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    {u : V} {x : V ≃ₗ[K] V} (hx : x ∈ rootGroup Q u) : g * x * g⁻¹ ∈ rootGroup Q (g u) := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [eichler_conj hg]
  exact ⟨g w, by rw [polar_map_of_mem hg, hw], rfl⟩

theorem conj_mem_rootGroup_of_apply_eq_smul {g : V ≃ₗ[K] V}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) {u : V} {c : K} (hgu : g u = c • u)
    {x : V ≃ₗ[K] V} (hx : x ∈ rootGroup Q u) : g * x * g⁻¹ ∈ rootGroup Q u := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [eichler_conj hg, hgu, eichler_smul_left]
  refine ⟨c • g w, ?_, rfl⟩
  rw [polar_smul_right_eq, ← polar_smul_left_eq, ← hgu, polar_map_of_mem hg, hw]

end CFSG.ClassicalGroups.Orthogonal

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Module
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem orthU_eichler_pow_nsmul {u w : V} (_hu : Q u = 0) (huw : polar Q u w = 0) (n : ℕ) :
    eichler Q u w ^ n = eichler Q u (n • w) := by
  induction n with
  | zero => simp [eichler_zero_right]
  | succ n ih =>
    have hnw : polar Q u (n • w) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul K, polar_smul_right_eq, huw, mul_zero]
    rw [pow_succ, ih, succ_nsmul, eichler_mul hnw huw]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem eichler_smul_mem_rootGroup_left {u w : V} (huw : polar Q u w = 0) (c : K) :
    eichler Q u (c • w) ∈ rootGroup Q u :=
  eichler_mem_rootGroup (by rw [polar_smul_right_eq, huw, mul_zero])

end CFSG.HardMathSupport.Dickson.Sec6.I1431.OrthL2

namespace CFSG.HardMathSupport.Lang.Coordinator.D4Bridge
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {F : Type} [Field F]

omit [Field F] in
public theorem _root_.CFSG.SeitzReduction.OmegaPilot.eichler_eq_eichler_neg {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K W} {u w : W} (hu : Q u = 0) (hw : Q w = 0) (huw : polar Q u w = 0) :
    eichler Q u w = eichler Q w (-u) := by
  have hwu : polar Q w (-u) = 0 := by rw [polar_neg_right, polar_comm, huw, neg_zero]
  refine LinearEquiv.ext fun x => ?_
  rw [eichler_apply hu huw, eichler_apply hw hwu, hw, QuadraticMap.map_neg, hu, polar_neg_right]
  module

end CFSG.HardMathSupport.Lang.Coordinator.D4Bridge

namespace CFSG.RankThree.GF2n.Smith81.OrthC5
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type*} {V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V] {q : QuadraticForm K V}

omit [CharP K 2] in
public theorem _root_.CFSG.SeitzReduction.OmegaPilot.eichler_apply_of_polar_left {a b x : V} (ha : q a = 0) (hb : polar q a b = 0)
    (hx : polar q x a = 0) : eichler q a b x = x - polar q x b • a := by
  rw [eichler_apply ha hb, hx]
  simp

end CFSG.RankThree.GF2n.Smith81.OrthC5

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
open scoped Matrix commutatorElement
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem eq_smul_of_commute_eichler (f : V →+ V) {u w x : V} (hu : Q u = 0)
    (hw : polar Q u w = 0) (hxu : polar Q x u = 0) (hxw : polar Q x w = 1) (l : K)
    (hE : f (eichler Q u (l • w) x) = eichler Q u (l • w) (f x)) :
    f (l • u) = (-(l * polar Q (f x) u)) • w +
      (l * polar Q (f x) w + l ^ 2 * Q w * polar Q (f x) u) • u := by
  have hl : polar Q u (l • w) = 0 := by rw [polar_smul_right_eq, hw, mul_zero]
  rw [eichler_apply hu hl x, eichler_apply hu hl (f x)] at hE
  simp only [hxu, hxw, polar_smul_right_eq, map_smul_eq_sq, zero_smul, add_zero, mul_zero,
    mul_one, map_sub] at hE
  linear_combination (norm := module) (-1 : K) • hE

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.ClassicalGroups.Orthogonal
open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} [CharP K 2]

omit [CharP K 2] in
public theorem _root_.CFSG.ClassicalGroups.Orthogonal.eichler_sub_mem_span_pair (e e' v : V) :
    eichler Q e e' v - v ∈ Submodule.span K {e, e'} := by
  obtain ⟨a, b, h⟩ := eichler_apply_eq_add (Q := Q) e e' v
  rw [h, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG.ClassicalGroups.Orthogonal
open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem _root_.CFSG.SeitzReduction.OmegaPilot.eichler_commute_of_apply_eq {g : V ≃ₗ[K] V}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) {u w : V} (hu : g u = u) (hw : g w = w) :
    g * eichler Q u w = eichler Q u w * g := by
  have hc := eichler_conj hg u w
  rw [hu, hw] at hc
  exact mul_inv_eq_iff_eq_mul.mp hc

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG.StandardType.RootCentOmega
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem _root_.CFSG.ClassicalGroups.Orthogonal.eichler_mul_self_charTwo [CharP K 2] (u w : V) : eichler Q u w * eichler Q u w = 1 := by
  by_cases hw : polar Q u w = 0
  · rw [eichler_mul hw hw, ← two_smul K w, CharTwo.two_eq_zero, zero_smul, eichler_zero_right]
  · rw [eichler_of_polar_ne_zero hw, one_mul]

end CFSG.StandardType.RootCentOmega

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem eichler_mem_span {e : N} {w : ℕ → N} {k : ℕ} {Y : Subgroup (N ≃ₗ[K'] N)}
    (hwe : ∀ j < k, polar QN e (w j) = 0) (hY : ∀ j < k, ∀ c : K', eichler QN e (c • w j) ∈ Y) :
    ∀ x ∈ Submodule.span K' (w '' Set.Iio k),
      polar QN e x = 0 ∧ ∀ c : K', eichler QN e (c • x) ∈ Y := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨hwe j hj, fun c => hY j hj c⟩
  | zero =>
    refine ⟨by rw [polar_zero_right], fun c => ?_⟩
    rw [smul_zero, eichler_zero_right]
    exact Y.one_mem
  | add x y hx hy ihx ihy =>
    have h1 : ∀ c : K', polar QN e (c • x) = 0 := fun c => by
      rw [polar_smul_right_eq, ihx.1, mul_zero]
    have h2 : ∀ c : K', polar QN e (c • y) = 0 := fun c => by
      rw [polar_smul_right_eq, ihy.1, mul_zero]
    refine ⟨by rw [polar_add_right, ihx.1, ihy.1, add_zero], fun c => ?_⟩
    rw [smul_add, ← eichler_mul (h1 c) (h2 c)]
    exact Y.mul_mem (ihx.2 c) (ihy.2 c)
  | smul a x hx ih =>
    refine ⟨by rw [polar_smul_right_eq, ih.1, mul_zero], fun c => ?_⟩
    rw [← mul_smul]
    exact ih.2 (c * a)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open scoped commutatorElement
variable {K : Type*} [Field K] [CharP K 2] {N : Type*} [AddCommGroup N] [Module K N] {Q : QuadraticForm K N}

public theorem _root_.CFSG.RankThree.GF2n.Smith81.eichler_apply_charTwo {a b : N} (ha : Q a = 0) (hb : Q b = 0)
    (hab : polar Q a b = 0) (x : N) :
    eichler Q a b x = x + polar Q x a • b + polar Q x b • a := by
  rw [eichler_apply ha hab, hb, zero_mul, add_zero, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.StandardType.GGQ2Frame.ExcPlacement
open CFSG
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap

public theorem rootGroup_isPGroup_two {K : Type} [Field K] [CharP K 2] {V : Type} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (u : V) : IsPGroup 2 (rootGroup Q u) := by
  intro g
  obtain ⟨w, hw, hwv⟩ := mem_rootGroup.mp g.2
  have hww : w + w = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h : w + w = (2 : K) • w := by
      rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h, h2, zero_smul]
  have hsq : eichler Q u w * eichler Q u w = 1 := by
    rw [eichler_mul hw hw, hww, eichler_zero_right]
  have hg2 : g * g = 1 := by
    refine Subtype.ext ?_
    show (g : V ≃ₗ[K] V) * (g : V ≃ₗ[K] V) = 1
    rw [show (g : V ≃ₗ[K] V) = eichler Q u w from hwv.symm]
    exact hsq
  refine ⟨1, ?_⟩
  show g ^ 2 = 1
  rw [pow_two]
  exact hg2

end CFSG.StandardType.GGQ2Frame.ExcPlacement

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Module
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem orthU_eichler_pow_ringChar (u w : V) : eichler Q u w ^ ringChar K = 1 := by
  by_cases hc : Q u = 0 ∧ polar Q u w = 0
  · rw [orthU_eichler_pow_nsmul hc.1 hc.2]
    have : ringChar K • w = 0 := by
      rw [← Nat.cast_smul_eq_nsmul K, ringChar.Nat.cast_ringChar, zero_smul]
    rw [this, eichler_zero_right]
  · rw [eichler_of_not hc, one_pow]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.SeitzReduction.OmegaPilot
open Subgroup
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open scoped MatrixGroups
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem eichler_smul_mem_rootGroup_right {u w : V} (hu : Q u = 0) (hw : Q w = 0)
    (huw : polar Q u w = 0) (t : K) : eichler Q u (t • w) ∈ rootGroup Q w := by
  have htw : Q (t • w) = 0 := by rw [QuadraticMap.map_smul, hw, smul_zero]
  have hutw : polar Q u (t • w) = 0 := by rw [polar_smul_right_eq, huw, mul_zero]
  rw [eichler_eq_eichler_neg hu htw hutw, eichler_smul_left]
  refine eichler_mem_rootGroup ?_
  rw [polar_smul_right_eq, polar_neg_right, polar_comm, huw, neg_zero, mul_zero]

end CFSG.SeitzReduction.OmegaPilot
