module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import CFSG.Shared.Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

public section

namespace CFSG.ClassicalGroups.Orthogonal

open QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Polar

variable (Q : QuadraticForm K V)

variable {Q} in
theorem polar_self_eq_zero {x : V} (hx : Q x = 0) : polar Q x x = 0 := by
  rw [HardMathSupport.Solomon.Coordinator.LBID4.polar_self_eq, hx, mul_zero]

theorem polar_smul_left_eq (c : K) (x y : V) : polar Q (c • x) y = c * polar Q x y := by
  rw [polar_smul_left, smul_eq_mul]

theorem polar_smul_right_eq (c : K) (x y : V) : polar Q x (c • y) = c * polar Q x y := by
  rw [polar_smul_right, smul_eq_mul]

variable {Q} in
theorem polar_map_of_mem {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    (x y : V) : polar Q (g x) (g y) = polar Q x y :=
  TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hg x y

variable {Q} in
theorem map_of_mem {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (x : V) :
    Q (g x) = Q x :=
  TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hg x

variable {Q} in
theorem exists_polar_ne_zero (hQ : (polarBilin Q).Nondegenerate) {x : V} (hx : x ≠ 0) :
    ∃ y, polar Q x y ≠ 0 := by
  by_contra! h
  exact hx (hQ.1 x fun y => by simpa using h y)

variable {Q} in
theorem eq_zero_of_polar_eq_zero (hQ : (polarBilin Q).Nondegenerate) {x : V}
    (hx : ∀ y, polar Q x y = 0) : x = 0 :=
  hQ.1 x fun y => by simpa using hx y

end Polar

section Group

theorem LinearEquiv.apply_inv_apply' (g : V ≃ₗ[K] V) (v : V) : g (g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, mul_inv_cancel]
  rfl

theorem LinearEquiv.inv_apply_apply' (g : V ≃ₗ[K] V) (v : V) : g⁻¹ (g v) = v := by
  rw [← mul_apply_eq_comp, inv_mul_cancel]
  rfl

theorem ext_apply {g h : V ≃ₗ[K] V} (H : ∀ v, g v = h v) : g = h :=
  LinearEquiv.ext H

end Group

section Scalars

variable (K V)

def scalars : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∃ c : K, ∀ v, g v = c • v}
  one_mem' := ⟨1, fun v => by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨d * c, fun v => by rw [mul_apply_eq_comp, hd, map_smul, hc, smul_smul]⟩
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, fun v => ?_⟩
    by_cases h : c = 0
    · have hv : v = 0 := by
        have := hc (g⁻¹ v)
        rwa [LinearEquiv.apply_inv_apply', h, zero_smul] at this
      simp [hv]
    · apply g.injective
      rw [LinearEquiv.apply_inv_apply', map_smul, hc, smul_smul, inv_mul_cancel₀ h, one_smul]

variable {K V}

theorem mem_scalars {g : V ≃ₗ[K] V} : g ∈ scalars K V ↔ ∃ c : K, ∀ v, g v = c • v :=
  Iff.rfl

theorem commute_of_mem_scalars {g : V ≃ₗ[K] V} (hg : g ∈ scalars K V) (h : V ≃ₗ[K] V) :
    g * h = h * g := by
  obtain ⟨c, hc⟩ := hg
  exact LinearEquiv.ext fun v => by rw [mul_apply_eq_comp, mul_apply_eq_comp, hc, hc,
    map_smul]

instance scalars_normal : (scalars K V).Normal where
  conj_mem g hg h := by
    rw [← commute_of_mem_scalars hg h, mul_inv_cancel_right]
    exact hg

end Scalars

section HypPair

structure HypPair (Q : QuadraticForm K V) where
  e : V
  f : V
  Q_e : Q e = 0
  Q_f : Q f = 0
  polar_ef : polar Q e f = 1

structure HypPair.Orth {Q : QuadraticForm K V} (P P' : HypPair Q) : Prop where
  ee : polar Q P.e P'.e = 0
  ef : polar Q P.e P'.f = 0
  fe : polar Q P.f P'.e = 0
  ff : polar Q P.f P'.f = 0

variable {Q : QuadraticForm K V}

namespace HypPair

theorem polar_fe (P : HypPair Q) : polar Q P.f P.e = 1 := by
  rw [polar_comm, P.polar_ef]

theorem polar_ee (P : HypPair Q) : polar Q P.e P.e = 0 := polar_self_eq_zero P.Q_e

theorem polar_ff (P : HypPair Q) : polar Q P.f P.f = 0 := polar_self_eq_zero P.Q_f

theorem e_ne_zero (P : HypPair Q) : P.e ≠ 0 := by
  intro h
  have := P.polar_ef
  rw [h, polar_zero_left] at this
  exact zero_ne_one this

theorem f_ne_zero (P : HypPair Q) : P.f ≠ 0 := by
  intro h
  have := P.polar_ef
  rw [h, polar_zero_right] at this
  exact zero_ne_one this

def swap (P : HypPair Q) : HypPair Q where
  e := P.f
  f := P.e
  Q_e := P.Q_f
  Q_f := P.Q_e
  polar_ef := P.polar_fe

def map (P : HypPair Q) {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    HypPair Q where
  e := g P.e
  f := g P.f
  Q_e := by rw [map_of_mem hg, P.Q_e]
  Q_f := by rw [map_of_mem hg, P.Q_f]
  polar_ef := by rw [polar_map_of_mem hg, P.polar_ef]

theorem Orth.symm {P P' : HypPair Q} (h : P.Orth P') : P'.Orth P where
  ee := by rw [polar_comm, h.ee]
  ef := by rw [polar_comm, h.fe]
  fe := by rw [polar_comm, h.ef]
  ff := by rw [polar_comm, h.ff]

end HypPair

end HypPair

end CFSG.ClassicalGroups.Orthogonal

end

namespace CFSG.ClassicalInvolution.RouteD.NonClassical
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem hypPair_ext {P P' : HypPair Q} (h1 : P.e = P'.e) (h2 : P.f = P'.f) : P = P' := by
  obtain ⟨e, f, a, b, c⟩ := P
  obtain ⟨e', f', a', b', c'⟩ := P'
  simp only at h1 h2
  subst h1 h2
  rfl

end CFSG.ClassicalInvolution.RouteD.NonClassical

namespace CFSG.StandardType.ClassicalBlocks

public lemma ggJS1_mem_adjoin_comm {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {S : Set (GL ι K)} {g : Matrix ι ι K}
    (hg : ∀ s ∈ S, (s : Matrix ι ι K) * g = g * (s : Matrix ι ι K))
    {ε : Matrix ι ι K} (hε : ε ∈ Algebra.adjoin K (Units.val '' S)) :
    g * ε = ε * g := by
  have hAle : Algebra.adjoin K (Units.val '' S) ≤
      Subalgebra.centralizer K ({g} : Set (Matrix ι ι K)) := by
    refine Algebra.adjoin_le ?_
    rintro y ⟨s, hs, rfl⟩
    change (s : Matrix ι ι K) ∈ Subalgebra.centralizer K ({g} : Set (Matrix ι ι K))
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (hg s hs).symm
  exact (Subalgebra.mem_centralizer_iff K).mp (hAle hε) g (Set.mem_singleton g)

end CFSG.StandardType.ClassicalBlocks

namespace CFSG

public lemma rck_inv_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (m : GL ι F) {ε : Matrix ι ι F}
    (hm : (m : Matrix ι ι F) * ε = ε * (m : Matrix ι ι F)) :
    (((m⁻¹ : GL ι F)) : Matrix ι ι F) * ε = ε * (((m⁻¹ : GL ι F)) : Matrix ι ι F) := by
  have hmm : (m : Matrix ι ι F) * (((m⁻¹ : GL ι F)) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hm'm : (((m⁻¹ : GL ι F)) : Matrix ι ι F) * (m : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (((m⁻¹ : GL ι F)) : Matrix ι ι F) * ε
      = (((m⁻¹ : GL ι F)) : Matrix ι ι F) * ε *
          ((m : Matrix ι ι F) * (((m⁻¹ : GL ι F)) : Matrix ι ι F)) := by
        rw [hmm, Matrix.mul_one]
    _ = (((m⁻¹ : GL ι F)) : Matrix ι ι F) * (ε * (m : Matrix ι ι F)) *
          (((m⁻¹ : GL ι F)) : Matrix ι ι F) := by simp only [Matrix.mul_assoc]
    _ = (((m⁻¹ : GL ι F)) : Matrix ι ι F) * ((m : Matrix ι ι F) * ε) *
          (((m⁻¹ : GL ι F)) : Matrix ι ι F) := by rw [← hm]
    _ = ε * (((m⁻¹ : GL ι F)) : Matrix ι ι F) := by
        rw [← Matrix.mul_assoc (((m⁻¹ : GL ι F)) : Matrix ι ι F)
              (m : Matrix ι ι F) ε, hm'm, Matrix.one_mul]

end CFSG

namespace CFSG.ClassicalInvolution.RouteD
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open scoped MatrixGroups
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem hypOrth_symm {P P' : HypPair Q} (h : P.Orth P') : P'.Orth P :=
  ⟨by rw [polar_comm]; exact h.ee, by rw [polar_comm]; exact h.fe,
    by rw [polar_comm]; exact h.ef, by rw [polar_comm]; exact h.ff⟩

end CFSG.ClassicalInvolution.RouteD

namespace CFSG.ClassicalGroups.Orthogonal
open Module
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem _root_.CFSG.SeitzReduction.SymplecticPilot.omegaInv_exists_polar_eq_one (hQ : (polarBilin Q).Nondegenerate) {x : V} (hx : x ≠ 0) :
    ∃ v, polar Q v x = 1 := by
  obtain ⟨v, hv⟩ := exists_polar_ne_zero hQ hx
  have hv' : polar Q v x ≠ 0 := by rwa [polar_comm]
  exact ⟨(polar Q v x)⁻¹ • v, by rw [polar_smul_left_eq, inv_mul_cancel₀ hv']⟩

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG
open scoped commutatorElement MatrixGroups
open Matrix
variable {K : Type} [Field K]

public theorem vecMulVec_mulVec_basis {ι : Type} [Fintype ι] (u w x : ι → K) :
    vecMulVec u w *ᵥ x = (w ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end CFSG

namespace CFSG.ClassicalInvolution.Q3.TL4.OrthQ8
open CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {S : Type} [Group S]

omit [Group S] in
public theorem _root_.CFSG.RankThree.PartOne.CTP.exists_anisotropic_of_nondegenerate (hQ : (polarBilin Q).Nondegenerate) [Nontrivial V] :
    ∃ v : V, Q v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_polar_ne_zero hQ hv
  apply hw
  show Q (v + w) - Q v - Q w = 0
  rw [hcon, hcon, hcon, sub_zero, sub_zero]

end CFSG.ClassicalInvolution.Q3.TL4.OrthQ8

namespace CFSG.StandardType.LieKnownR2.POmega.Radical
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open scoped commutatorElement

public theorem o2_linearIndependent_apply {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {P P' : HypPair Q} (h : P.Orth P') :
    LinearIndependent K ![P.e, P'.e] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (polar Q P.f) hst
  have h2 := congrArg (polar Q P'.f) hst
  simp only [polar_add_right, polar_smul_right_eq, P.polar_fe, h.fe, polar_comm Q P'.f P.e,
    h.ef, P'.polar_fe, polar_zero_right] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

end CFSG.StandardType.LieKnownR2.POmega.Radical

namespace CFSG.LieType.SeitzGeneration.RootPairOrth
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem polar_plane {c₁ c₂ : V} (h1 : Q c₁ = 0) (h2 : Q c₂ = 0) (h12 : polar Q c₁ c₂ = 0)
    (a b a' b' : K) : polar Q (a • c₁ + b • c₂) (a' • c₁ + b' • c₂) = 0 := by
  have h21 : polar Q c₂ c₁ = 0 := by rw [polar_comm, h12]
  simp only [polar_add_left, polar_add_right, polar_smul_left_eq, polar_smul_right_eq,
    polar_self_eq_zero h1, polar_self_eq_zero h2, h12, h21]
  ring

end CFSG.LieType.SeitzGeneration.RootPairOrth

namespace CFSG.LieType.SeitzGeneration.RootPairOrth
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem Q_plane {c₁ c₂ : V} (h1 : Q c₁ = 0) (h2 : Q c₂ = 0) (h12 : polar Q c₁ c₂ = 0) (a b : K) :
    Q (a • c₁ + b • c₂) = 0 := by
  rw [QuadraticMap.map_add Q (a • c₁) (b • c₂), map_smul_eq_sq, map_smul_eq_sq, h1, h2,
    polar_smul_left_eq, polar_smul_right_eq, h12]
  ring

end CFSG.LieType.SeitzGeneration.RootPairOrth

namespace CFSG.RankThree.GF2n.Stroth80
variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] in
public theorem _root_.CFSG.ClassicalGroups.Orthogonal.FramedPlanes.orthogonal_sup_eq_inf (B : LinearMap.BilinForm K E) (U W : Submodule K E) :
    B.orthogonal (U ⊔ W) = B.orthogonal U ⊓ B.orthogonal W := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu), fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨hU, hW⟩ n hn
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hn
    rw [map_add, LinearMap.add_apply, hU u hu, hW w hw, add_zero]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame
open QuadraticMap
open CFSG.ClassicalGroups.Orthogonal
open scoped MatrixGroups
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} [FiniteDimensional K V]

omit [FiniteDimensional K V] in
public theorem orth_of_mem {U U' : Submodule K V} (horth : ∀ x ∈ U, ∀ y ∈ U', polar Q x y = 0)
    {P P' : HypPair Q} (he : P.e ∈ U) (hf : P.f ∈ U) (he' : P'.e ∈ U') (hf' : P'.f ∈ U') :
    P.Orth P' :=
  ⟨horth _ he _ he', horth _ he _ hf', horth _ hf _ he', horth _ hf _ hf'⟩

end CFSG.ClassicalInvolution.Models.OrthogonalPairs.Frame

namespace CFSG

public lemma tck_factor {A K E : Type*} [Ring A] [Ring K] [Ring E] (π : A →+* K)
    (hπ : Function.Surjective π) (ρ : A →+* E) (hker : ∀ a, π a = 0 → ρ a = 0) :
    ∃ φ : K →+* E, ∀ a, φ (π a) = ρ a :=
  ⟨RingHom.liftOfSurjective π hπ ⟨ρ, fun a ha => hker a ha⟩, fun a =>
    RingHom.liftOfSurjective_comp_apply π hπ ⟨ρ, fun a ha => hker a ha⟩ a⟩

end CFSG

namespace CFSG.ClassicalGroups.Orthogonal
open Module
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem axis_map_eq_zero {P R : HypPair Q} (h : P.Orth R) {x : V}
    (hx : x ∈ Submodule.span K {P.e, R.e}) : Q x = 0 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, P.Q_e, R.Q_e,
    polar_smul_left, polar_smul_right, h.ee]
  simp

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG

public theorem _root_.CFSG.GroupTheory.WeirSylow.finrank_quadPlus_space {K : Type} [Field K] (ℓ : ℕ) :
    Module.finrank K (Fin ℓ ⊕ Fin ℓ → K) = 2 * ℓ := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  ring

end CFSG

namespace CFSG.StandardType.OmNonsplit

public theorem zpow_apply_eq_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {a : V ≃ₗ[K] V} {v : V} (h : a v = v) (k : ℤ) : (a ^ k) v = v := by
  have hs : a ∈ MulAction.stabilizer (V ≃ₗ[K] V) v := h
  exact Subgroup.zpow_mem _ hs k

end CFSG.StandardType.OmNonsplit
