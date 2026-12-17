module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.QuadraticForm.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.QuadraticForm.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open scoped Matrix in
open Module in
theorem exists_totallySingular_of {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (Q : QuadraticForm K (ι → K)) (f : Fin 3 → ι) (hf : Function.Injective f)
    (h0 : ∀ v : ι → K, (∀ i, i ∉ Set.range f → v i = 0) → Q v = 0) :
    ∃ T : Submodule K (ι → K), finrank K T = 3 ∧ ∀ x ∈ T, Q x = 0 := by
  let g : Fin 3 → ι → K := fun k => Pi.single (f k) 1
  have hg : LinearIndependent K g := by
    convert (Pi.basisFun K ι).linearIndependent.comp f hf using 1
    funext k
    simp [g]
  let S : Submodule K (ι → K) :=
    { carrier := {v | ∀ i, i ∉ Set.range f → v i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c v hv i hi => by simp [hv i hi] }
  refine ⟨Submodule.span K (Set.range g), ?_, fun x hx => h0 x ?_⟩
  · rw [finrank_span_eq_card hg, Fintype.card_fin]
  · have hle : Submodule.span K (Set.range g) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩ i hi
      have hne : i ≠ f k := fun h => hi ⟨k, h.symm⟩
      simp [g, hne]
    exact hle hx

lemma nbrpom_polar_eq_dot {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) (x y : ι → F) :
    QuadraticMap.polar Q x y =
      dotProduct x ((LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)).mulVec y) := by
  have h1 : (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)) =
      LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) := rfl
  rw [h1]
  rw [← Matrix.toBilin'_apply' (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)) x y,
    Matrix.toBilin'_toMatrix', QuadraticMap.polarBilin_apply_apply]

open scoped Matrix in
open QuadraticMap in
theorem quad_add_eq_add_polar {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v w : V) : Q (v + w) = Q v + Q w + polar Q v w := by
  simp only [polar]
  abel

section

open Module QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem q_eq_zero_of_mem_span {Q : QuadraticForm K V} {s : Set V} (hQ : ∀ x ∈ s, Q x = 0)
    (hB : ∀ x ∈ s, ∀ y ∈ s, polar Q x y = 0) : ∀ x ∈ Submodule.span K s, Q x = 0 := by
  have h1 : ∀ x ∈ Submodule.span K s, ∀ y ∈ s, polar Q x y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem z hz => exact hB z hz y hy
    | zero => exact polar_zero_left Q y
    | add a b _ _ ha hb => rw [polar_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [polar_smul_left, ha, smul_zero]
  have h2 : ∀ x ∈ Submodule.span K s, ∀ y ∈ Submodule.span K s, polar Q x y = 0 := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact h1 x hx z hz
    | zero => exact polar_zero_right Q x
    | add a b _ _ ha hb => rw [polar_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [polar_smul_right, ha, smul_zero]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact hQ z hz
  | zero => exact Q.map_zero
  | add a b ha' hb' ha hb =>
    have h := h2 a ha' b hb'
    rw [polar, ha, hb, sub_zero, sub_zero] at h
    exact h
  | smul c a _ ha => rw [QuadraticMap.map_smul, ha, smul_zero]

end

section

open Module QuadraticMap
variable {K : Type} [Field K] [Finite K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [Finite K] [CharP K 2] [FiniteDimensional K V] in
theorem Q_sum_add {ι : Type} (S : Finset ι) (v : ι → V) (x : V)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → polar Q (v i) (v j) = 0)
    (hx : ∀ i ∈ S, polar Q (v i) x = 0) :
    Q (∑ i ∈ S, v i + x) = ∑ i ∈ S, Q (v i) + Q x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hsum : polar Q (v a) (∑ i ∈ S, v i) = ∑ i ∈ S, polar Q (v a) (v i) := by
      simp only [← QuadraticMap.polarBilin_apply_apply, map_sum]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_assoc, QuadraticMap.map_add (⇑Q),
      ih (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij) (fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      polar_add_right, hsum, hx a (Finset.mem_insert_self a S),
      Finset.sum_eq_zero fun i hi => horth a (Finset.mem_insert_self a S) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)), add_zero, add_zero, add_assoc]

end

section

open QuadraticMap
variable {F : Type} {V : Type} [Field F] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} [Invertible (2 : F)] [FiniteDimensional F V]

omit [Invertible (2 : F)] [FiniteDimensional F V] in
theorem polarBilin_isRefl (Q : QuadraticForm F V) : (polarBilin Q).IsRefl := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢
  rw [polar_comm]
  exact h

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] [CharP K 2]

theorem polar_self_char_two (Q : QuadraticForm K V) (x : V) : polar Q x x = 0 := by
  rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem orth_Q_add_ef {w₁ w₂ : V} (hQ₁ : Q w₁ = 0) (hQ₂ : Q w₂ = 0)
    (hw : polar Q w₁ w₂ = 1) : Q (w₁ + w₂) = 1 := by
  rw [QuadraticMap.map_add (⇑Q), hQ₁, hQ₂, hw, zero_add, zero_add]

theorem polar_eq_zero_of_singular {T : Submodule K V} (hT : ∀ x ∈ T, Q x = 0)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) : polar Q x y = 0 := by
  rw [polar, hT _ (T.add_mem hx hy), hT x hx, hT y hy, sub_zero, sub_zero]

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {φ : K ≃+* K} {T : V ≃+ V} (hTQ : ∀ x, Q (T x) = φ (Q x))

include hTQ in
theorem polar_map_semilinear (x y : V) : polar Q (T x) (T y) = φ (polar Q x y) := by
  rw [polar, polar, ← map_add, hTQ, hTQ, hTQ, map_sub, map_sub]

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} {V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

theorem polar_iso (e : V ≃ₗ[K] V') (he : ∀ x, Q' (e x) = Q x) (x y : V) :
    polar Q' (e x) (e y) = polar Q x y := by
  simp only [polar, ← map_add, he]

end

section

open QuadraticMap
variable {K : Type} [Field K] [Finite K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [Finite K] [FiniteDimensional K V] in
theorem restrict_eq_comp (U : Submodule K V) : Q.restrict U = Q.comp U.subtype :=
  QuadraticMap.ext fun _ => rfl

end

section

open QuadraticMap
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem polar_comp_subtype' (S : Submodule K V) (a b : S) :
    polar (Q.comp S.subtype) a b = polar Q (a : V) (b : V) := by
  simp [polar, QuadraticMap.comp_apply]

theorem polar_map {g : V ≃ₗ[K] V} (hg : ∀ v, Q (g v) = Q v) (x y : V) :
    polar Q (g x) (g y) = polar Q x y := by
  simp only [QuadraticMap.polar, ← map_add, hg]

end

section

variable {K : Type u} [Field K] {d : ℕ}

theorem exists_nonzero_value (Q : QuadraticForm K (Fin d → K)) (hQ : Q ≠ 0) :
    ∃ v, Q v ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ
  ext v
  exact h v

end

section

universe v

open QuadraticMap in
lemma cM1_exists_Q_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (Q : QuadraticForm K (Fin d → K)) (hnd : (polarBilin Q).Nondegenerate) :
    ∃ v, Q v ≠ 0 := by
  by_contra h
  simp only [not_exists, not_ne_iff] at h
  let i : Fin d := ⟨0, hd⟩
  have hx : (Pi.single i (1 : K) : Fin d → K) ≠ 0 := by
    intro hz
    have h1 := congrFun hz i
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  refine hx (hnd.1 (Pi.single i (1 : K)) fun z => ?_)
  rw [polarBilin_apply_apply]
  simp [polar, h]

theorem even_card_of_polarBilin_nondegenerate {ι K : Type} [Fintype ι] [Field K] [CharP K 2]
    (Φ : QuadraticForm K (ι → K)) (hΦ : (QuadraticMap.polarBilin Φ).Nondegenerate) :
    Even (Fintype.card ι) := by
  have hAlt : (QuadraticMap.polarBilin Φ).IsAlt := by
    intro x
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
      ← Nat.cast_smul_eq_nsmul (R := K) 2 (Φ x), CharP.cast_eq_zero, zero_smul]
  have h := LinearMap.BilinForm.IsAlt.even_finrank hAlt hΦ
  rwa [Module.finrank_fintype_fun_eq_card] at h

lemma fepome_polar_of_isometry {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) (M : Matrix ι ι F)
    (hM : ∀ x : ι → F, Q (M.mulVec x) = Q x) :
    ∀ x y : ι → F, QuadraticMap.polar Q (M.mulVec x) (M.mulVec y) =
      QuadraticMap.polar Q x y := by
  intro x y
  rw [QuadraticMap.polar, QuadraticMap.polar, ← Matrix.mulVec_add, hM (x + y), hM x, hM y]

lemma fepome_quad_add_three_expand {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (a b c : V) :
    Q (a + b + c) = Q a + Q b + Q c + QuadraticMap.polar Q a b +
      QuadraticMap.polar Q a c + QuadraticMap.polar Q b c := by
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.polar_add_left]
  abel

theorem ggOmW5a_polar_apply {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u v : V) :
    Q (u + v) - Q u - Q v = QuadraticMap.polar Q u v := rfl

lemma ggOmegaBlk_G_transpose {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) :
    Matrix.transpose ((LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)).map (RingHom.id F))
      = LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) := by
  rw [show (⇑(RingHom.id F) : F → F) = id from rfl, Matrix.map_id]
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply]
  exact QuadraticMap.polar_comm Q (Pi.single j 1) (Pi.single i 1)

lemma kgLangCAux_polar_comp {ι 𝕂 : Type} [Fintype ι] [Field 𝕂]
    (Q : QuadraticForm 𝕂 (ι → 𝕂)) (x : Matrix ι ι 𝕂) (u v : ι → 𝕂) :
    QuadraticMap.polar (Q.comp (Matrix.mulVecLin x)) u v
      = QuadraticMap.polar Q (x.mulVec u) (x.mulVec v) := by
  simp only [QuadraticMap.polar, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add]

lemma nbrpom_polar_matrix_transpose_eq {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] (Q : QuadraticForm F (ι → F)) :
    Matrix.transpose (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)) =
      LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) := by
  ext i j
  simp only [Matrix.transpose_apply, LinearMap.toMatrix₂'_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]

theorem om6_singular_of_eigen {K : Type} [Field K] {V : Type} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {T : V ≃ₗ[K] V} (hT : ∀ v, Q (T v) = Q v) {u : V}
    {ν : K} (hTu : T u = ν • u) (hν : ν ^ 2 ≠ 1) : Q u = 0 := by
  have h := hT u
  rw [hTu, QuadraticMap.map_smul, smul_eq_mul, ← sq] at h
  have : (ν ^ 2 - 1) * Q u = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hν)

open Module in
theorem om9_exists_mem_ne_zero_polar_eq_zero₂ {K : Type} [Field K] {V : Type} [AddCommGroup
    V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} {Y : Submodule K V} (hY : 3 ≤
    finrank K Y) (x x' : V) :
    ∃ y ∈ Y, y ≠ 0 ∧ QuadraticMap.polar Q x y = 0 ∧ QuadraticMap.polar Q x' y = 0 := by
  by_contra H
  push Not at H
  let f : Y →ₗ[K] K × K := LinearMap.prod ((QuadraticMap.polarBilin Q x).domRestrict Y)
    ((QuadraticMap.polarBilin Q x').domRestrict Y)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    exact H y y.2 (fun h => hy0 (Subtype.ext h)) (congrArg Prod.fst hy) (congrArg Prod.snd hy)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self] at this
  omega

open QuadraticMap in
theorem omegaA2_isRefl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : (polarBilin Q).IsRefl := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢
  rwa [polar_comm Q]

lemma owPo_polar_weightedSumSquares {K : Type*} [CommRing K] {d : ℕ}
    (w : Fin d → K) (x y : Fin d → K) :
    QuadraticMap.polar (QuadraticMap.weightedSumSquares K w) x y =
      2 * ∑ i, w i * (x i * y i) := by
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem polarGram_isUnit_det {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    IsUnit (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)).det := by
  have h1 : (LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q)) =
      LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) := rfl
  rw [h1]
  exact isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp
    ((LinearMap.BilinForm.nondegenerate_toMatrix'_iff).mpr hQ))

theorem sdo_nontrivial_of_threeSingular {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V}
    (hT : ∃ U : Submodule K V, Module.finrank K U = 3 ∧ ∀ u ∈ U, Q u = 0) :
    Nontrivial V := by
  obtain ⟨U, hU, -⟩ := hT
  exact Module.nontrivial_of_finrank_pos (R := K)
    (lt_of_lt_of_le (by omega) (Submodule.finrank_le U))

section

open Matrix QuadraticMap
variable {K : Type} [Field K] {d : ℕ} {Q : QuadraticForm K (Fin d → K)}

theorem polar_mulVec_sim {g : Matrix (Fin d) (Fin d) K} {μ : K}
    (hg : ∀ v, Q (g *ᵥ v) = μ * Q v) (a b : Fin d → K) :
    polar Q (g *ᵥ a) (g *ᵥ b) = μ * polar Q a b := by
  unfold QuadraticMap.polar
  rw [← Matrix.mulVec_add, hg, hg, hg]
  ring

end

section

open Module QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem polar_span_axis_eq_zero {a b w x : V} (hx : x ∈ Submodule.span K {a, b})
    (ha : polar Q a w = 0) (hb : polar Q b w = 0) : polar Q x w = 0 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [polar_add_left, polar_smul_left, polar_smul_left, ha, hb]
  simp

end

section

open QuadraticMap
variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}

end

section

open QuadraticMap
variable {K : Type*} [Field K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V] {Qf : QuadraticForm K V}

theorem copl_polar_self (x : V) : polar Qf x x = 0 := by
  rw [polar_self, CharTwo.two_nsmul]

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem omegaA2_map_add_smul (Q : QuadraticForm K V) (v w : V) (μ : K) :
    Q (v + μ • w) = Q v + μ * polar Q v w + μ ^ 2 * Q w := by
  rw [QuadraticMap.map_add Q v (μ • w), QuadraticMap.map_smul, polar_smul_right]
  simp only [smul_eq_mul]
  ring

theorem orthRoot_isAlt [CharP K 2] (Q : QuadraticForm K V) : (polarBilin Q).IsAlt := fun x => by
  rw [polarBilin_apply_apply, polar_self, two_nsmul, CharTwo.add_self_eq_zero]

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem nondeg_of_forall (h : ∀ v, (∀ w, polar Q v w = 0) → v = 0) :
    (polarBilin Q).Nondegenerate :=
  ⟨fun v hv => h v fun w => by simpa using hv w,
    fun w hw => h w fun v => by rw [polar_comm]; simpa using hw v⟩

end

section

open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} [CharP K 2] {T : V ≃ₗ[K] V} (hT : ∀ x, Q (T x) = Q x)

end

section

open QuadraticMap
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem ne_zero_of_map_eq_one' {V : Type*} [AddCommGroup V] [Module K V]
    {R : QuadraticForm K V} {x : V} (hx : R x = 1) : x ≠ 0 := fun h => by
  rw [h, QuadraticMap.map_zero] at hx
  exact zero_ne_one hx

theorem polar_self_eq_zero' {V : Type*} [AddCommGroup V] [Module K V]
    (R : QuadraticForm K V) (x : V) : polar R x x = 0 := by
  rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]

end

section

open QuadraticMap
variable {K : Type} [Field K] [CharP K 2] {m : ℕ} {Q : QuadraticForm K (Fin m → K)}

omit [CharP K 2] in
theorem ne_zero_of_quad_eq_one {x : Fin m → K} (hx : Q x = 1) : x ≠ 0 := by
  rintro rfl
  rw [QuadraticMap.map_zero] at hx
  exact zero_ne_one hx

end

section

open QuadraticMap
variable {K : Type} [Field K] {d : ℕ} {Q : QuadraticForm K (Fin d → K)}

theorem polar_expand_right (v w : Fin d → K) :
    polar Q v w = ∑ c, w c * polar Q v (Pi.single c 1 : Fin d → K) := by
  have hw : w = ∑ c, w c • (Pi.single c 1 : Fin d → K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [← polarBilin_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, polarBilin_apply_apply, smul_eq_mul]

end

section

open QuadraticMap (polar polar_comm polar_smul_left polar_smul_right polar_sub_left polar_sub_right polar_add_left polar_add_right polar_self)
open Module
variable {k : Type} [Field k] [Finite k] [CharP k 2] {V : Type} [AddCommGroup V] [Module k V] {Q : QuadraticForm k V}

end

section

open QuadraticMap Module
variable {K : Type*} [Field K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V] {Qf : QuadraticForm K V} [FiniteDimensional K V]

omit [CharP K 2] [FiniteDimensional K V] in
theorem qf_add_three_smul (a b c : K) (p q s : V) :
    Qf (a • p + b • q + c • s) = a * a * Qf p + b * b * Qf q + c * c * Qf s
      + a * b * polar Qf p q + a * c * polar Qf p s + b * c * polar Qf q s := by
  simp only [QuadraticMap.map_add Qf, QuadraticMap.map_smul Qf,
    QuadraticMap.polar_add_left Qf, QuadraticMap.polar_smul_left Qf,
    QuadraticMap.polar_smul_right Qf, smul_eq_mul]
  ring

end

section

open QuadraticMap Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

end

section

open scoped Classical
open Module QuadraticMap
variable {K : Type} [Field K] [Finite K] [CharP K 2] {U : Type} [AddCommGroup U] [Module K U] {Q : QuadraticForm K U}

end

section

open scoped Pointwise
open QuadraticMap
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem polar_eq_zero_of_totally_singular {Q : QuadraticForm K V} {M : Submodule K V}
    (hM : ∀ x ∈ M, Q x = 0) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    polar Q x y = 0 := by
  rw [polar, hM (x + y) (M.add_mem hx hy), hM x hx, hM y hy]
  simp

end

section

open scoped commutatorElement
open QuadraticMap
variable {K : Type} {V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [Finite K] [FiniteDimensional K V] in
lemma polar_map_invol {A : V →ₗ[K] V} (hAQ : ∀ v, Q (A v) = Q v) (u w : V) :
    polar Q (A u) (A w) = polar Q u w := by
  unfold QuadraticMap.polar
  rw [← map_add, hAQ, hAQ, hAQ]

end

section

variable {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem isOrtho_of_polar {x y : V} (h : QuadraticMap.polar Q x y = 0) : Q.IsOrtho x y := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply]
  exact h

end

end

end CFSG

end

namespace CFSG.StandardType.TableC

public lemma og_isometry_of_quad {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (Q : QuadraticForm F (ι → F)) (M : Matrix ι ι F)
    (hM : ∀ x : ι → F, Q (M.mulVec x) = Q x) :
    M.transpose * LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) * M =
      LinearMap.toMatrix₂' F (QuadraticMap.polarBilin Q) := by
  have hpol : ∀ x y, QuadraticMap.polar Q (M.mulVec x) (M.mulVec y) = QuadraticMap.polar Q x y := by
    intro x y
    rw [QuadraticMap.polar, QuadraticMap.polar, ← Matrix.mulVec_add, hM (x + y), hM x, hM y]
  apply (LinearEquiv.injective Matrix.toBilin')
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← nbrpom_polar_eq_dot Q (M.mulVec x) (M.mulVec y),
    ← nbrpom_polar_eq_dot Q x y]
  exact hpol x y

end CFSG.StandardType.TableC

namespace CFSG.StandardType.A8Coord

public theorem om6_polar_eq_zero_of_eigen {K : Type} [Field K] {V : Type} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {T : V ≃ₗ[K] V} (hT : ∀ v, Q (T v) = Q v) {x y : V}
    {l n : K} (hx : T x = l • x) (hy : T y = n • y) (hln : l * n ≠ 1) :
    QuadraticMap.polar Q x y = 0 := by
  have h := polar_map hT x y
  rw [hx, hy, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at h
  have : (l * n - 1) * QuadraticMap.polar Q x y = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hln)

end CFSG.StandardType.A8Coord
