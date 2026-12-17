module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Sum.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideA315h_det_conj {F : Type} [Field F] (X Y : GL (Fin 3) F) :
    Matrix.GeneralLinearGroup.det (X * Y * X⁻¹) = Matrix.GeneralLinearGroup.det Y := by
  rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det X), mul_assoc,
    mul_inv_cancel, mul_one]

theorem burnsideB4h_mulVec_ne_zero {K : Type} [Field K] (g : GL (Fin 4) K) {v : Fin 4 → K}
    (hv : v ≠ 0) : g.1.mulVec v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (g⁻¹).1.mulVec h
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

theorem burnsideF4c_image_one {index : Type} [Fintype index] [DecidableEq index] {K : Type}
    [Field K] (S : Set (index → K)) :
    (fun vector => ((1 : GL index K) : Matrix index index K).mulVec vector) '' S = S := by
  simp

theorem card_GL3_two {F : Type} [Field F] [Fintype F] (hF : Fintype.card F = 2) :
    Nat.card (GL (Fin 3) F) = 168 := by
  rw [Matrix.card_GL_field, hF, Fin.prod_univ_three]
  norm_num

theorem card_GL_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nat.card (GL (Fin 3) K) = 168 := by
  have := Fintype.ofFinite K
  have h := Matrix.card_GL_field (n := 3) (𝔽 := K)
  rw [← Nat.card_eq_fintype_card, hK] at h
  rw [h]
  decide

theorem card_GL_two_five : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := Matrix.card_GL_field (𝔽 := ZMod 5) 2
  simp only [Fin.prod_univ_two, ZMod.card, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  rw [h]
  norm_num

theorem coe_map_gl {k L : Type*} [CommRing k] [CommRing L] (f : k →+* L) (A : GL (Fin 8) k) :
    ((Matrix.GeneralLinearGroup.map f A : GL (Fin 8) L) : Matrix (Fin 8) (Fin 8) L) =
      (A : Matrix (Fin 8) (Fin 8) k).map f := by
  simp [Matrix.GeneralLinearGroup.map]

open Matrix in
theorem coe_scalar_eq_smul {K : Type} [Field K] (c : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin 3) c : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      (c : K) • 1 := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

theorem commute_of_lt_two {K : Type} [Field K] {m : ℕ} (hm : m < 2) (g h : GL (Fin m) K) :
    g * h = h * g := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact Subsingleton.elim _ _
  · apply Units.ext
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [Matrix.mul_apply, mul_comm]

theorem det_conj_eq {K : Type} [Field K] (g a : GL (Fin 3) K) :
    ((g * a * g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det =
      (a : Matrix (Fin 3) (Fin 3) K).det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

theorem det_eq_one_of_mem_closure {K : Type} [Field K] {X : Set (GL (Fin 3) K)}
    (hX : ∀ A ∈ X, (A : Matrix (Fin 3) (Fin 3) K).det = 1) {g : GL (Fin 3) K}
    (hg : g ∈ Subgroup.closure X) : (g : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  have h1 : g ∈ (Matrix.GeneralLinearGroup.det : GL (Fin 3) K →* Kˣ).ker := by
    refine (Subgroup.closure_le _).2 ?_ hg
    intro A hA
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact hX A hA
  have h2 := congrArg Units.val (MonoidHom.mem_ker.1 h1)
  rwa [Matrix.GeneralLinearGroup.val_det_apply] at h2

theorem det_ne_zero_gl {F : Type} [Field F] (G : GL (Fin 2) F) : G.val.det ≠ 0 := by
  have := (Matrix.GeneralLinearGroup.det G).ne_zero
  rwa [Matrix.GeneralLinearGroup.val_det_apply] at this

theorem det_scalar_three {K : Type} [Field K] (c : Kˣ) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 3) c) = c ^ 3 := by
  ext
  simp

open scoped Classical in
open Matrix in
theorem det_scalar_two {F : Type} [Field F] (a : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) a : GL (Fin 2) F) = a ^ 2 := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  simp [GeneralLinearGroup.scalar, sq]

open Matrix LinearMap in
theorem exists_diagonal_congr {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : Mᵀ = M) :
    ∃ (g : GL (Fin n) K) (d : Fin n → K),
      (g : Matrix (Fin n) (Fin n) K)ᵀ * M * (g : Matrix (Fin n) (Fin n) K) = Matrix.diagonal d := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have hsymm : LinearMap.IsSymm (Matrix.toBilin' M) := by
    refine ⟨fun x y => ?_⟩
    simp only [Matrix.toBilin'_apply', RingHom.id_apply]
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (V := Fin n → K) (K := K)
    (B := Matrix.toBilin' M) hsymm
  let v' := v.reindex (finCongr (Module.finrank_fin_fun K))
  have hv' : ∀ i j, i ≠ j → Matrix.toBilin' M (v' i) (v' j) = 0 := by
    intro i j hij
    have := hv (i := (finCongr (Module.finrank_fin_fun K)).symm i)
      (j := (finCongr (Module.finrank_fin_fun K)).symm j) (by simpa using hij)
    simpa [v'] using this
  have hinv : Invertible ((Pi.basisFun K (Fin n)).toMatrix v') :=
    (Pi.basisFun K (Fin n)).invertibleToMatrix v'
  let g : GL (Fin n) K := ⟨_, _, hinv.mul_invOf_self, hinv.invOf_mul_self⟩
  refine ⟨g, fun i => Matrix.toBilin' M (v' i) (v' i), ?_⟩
  ext i j
  have hg : (g : Matrix (Fin n) (Fin n) K) = Matrix.of fun a b => v' b a := by
    ext a b
    simp [g, Module.Basis.toMatrix_apply]
  rw [hg]
  have key : ((Matrix.of fun a b => v' b a)ᵀ * M * (Matrix.of fun a b => v' b a)) i j =
      Matrix.toBilin' M (v' i) (v' j) := by
    simp only [Matrix.toBilin'_apply', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [key]
  by_cases hij : i = j
  · subst hij; simp
  · rw [hv' i j hij, Matrix.diagonal_apply_ne _ hij]

open Matrix in
theorem glScalar_comm {K : Type} [Field K] (u : Kˣ) (x : GL (Fin 3) K) :
    x * GeneralLinearGroup.scalar (Fin 3) u = GeneralLinearGroup.scalar (Fin 3) u * x :=
  (GeneralLinearGroup.scalar_commute u x).symm

open scoped MatrixGroups in
open Matrix in
theorem glScalar_mulVec {n : ℕ} {K : Type} [Field K] (u : Units K) (c : Fin n → K) :
    ((GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ c =
      (u : K) • c := by
  rw [GeneralLinearGroup.coe_scalar]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem glTwoSol_det_conj {K : Type} [Field K] (g a : GL (Fin 2) K) :
    (g * a * g⁻¹ : GL (Fin 2) K).val.det = a.val.det := by
  have h : (g⁻¹ : GL (Fin 2) K).val.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc g.val.det * a.val.det * (g⁻¹ : GL (Fin 2) K).val.det
      = a.val.det * ((g⁻¹ : GL (Fin 2) K).val.det * g.val.det) := by ring
    _ = a.val.det := by rw [h, mul_one]

theorem gl_comm_of_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1) (a b : GL (Fin n) R) :
    a * b = b * a := by
  apply Units.ext
  ext i j
  interval_cases n
  · exact Fin.elim0 i
  · simp [Matrix.mul_apply, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, mul_comm]

theorem gl_map_symm_map {K K' : Type} [Field K] [Field K'] (e : K ≃+* K') (g : GL (Fin 6) K') :
    Matrix.GeneralLinearGroup.map (e : K →+* K')
      (Matrix.GeneralLinearGroup.map (e.symm : K' →+* K) g) = g := by
  apply Units.ext
  ext i j
  simp

theorem gl_one_mul_comm {F : Type} [Field F] (a b : GL (Fin 1) F) : a * b = b * a := by
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem gl_symm_map_map {K K' : Type} [Field K] [Field K'] (e : K ≃+* K') (g : GL (Fin 6) K) :
    Matrix.GeneralLinearGroup.map (e.symm : K' →+* K)
      (Matrix.GeneralLinearGroup.map (e : K →+* K') g) = g := by
  apply Units.ext
  ext i j
  simp

theorem lbi_scalar_injective {F : Type} [Field F] {c c' : Fˣ}
    (h : Matrix.GeneralLinearGroup.scalar (Fin 3) c = Matrix.GeneralLinearGroup.scalar (Fin 3) c') :
    c = c' := by
  have := congrArg (fun A : GL (Fin 3) F => (A : Matrix (Fin 3) (Fin 3) F) 0 0) h
  apply Units.ext
  simpa using this

open Matrix in
theorem mat_of_conj_scalar {K : Type} [Field K] {h D : GL (Fin 3) K} {c : Kˣ}
    (hc : h * D * h⁻¹ = GeneralLinearGroup.scalar (Fin 3) c * D) :
    (h : Matrix (Fin 3) (Fin 3) K) * (D : Matrix (Fin 3) (Fin 3) K) =
      (c : K) • ((D : Matrix (Fin 3) (Fin 3) K) * (h : Matrix (Fin 3) (Fin 3) K)) := by
  have h1 : h * D = GeneralLinearGroup.scalar (Fin 3) c * D * h := mul_inv_eq_iff_eq_mul.mp hc
  have h2 := congrArg (fun A : GL (Fin 3) K => (A : Matrix (Fin 3) (Fin 3) K)) h1
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h2
  rw [h2, Matrix.smul_eq_diagonal_mul, Matrix.mul_assoc]

open scoped Matrix MatrixGroups in
theorem mp_toGL_injective {L : Type} [Field L] :
    Function.Injective (Matrix.SpecialLinearGroup.toGL : SL(3, L) →* GL (Fin 3) L) :=
  fun _ _ h => Subtype.ext (congrArg (fun G : GL (Fin 3) L => (G : Matrix (Fin 3) (Fin 3) L)) h)

theorem natCard_GL {F : Type*} [Field F] [Finite F] (a : ℕ) :
    Nat.card (GL (Fin a) F) = ∏ i : Fin a, (Nat.card F ^ a - Nat.card F ^ (i : ℕ)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card (α := F)]

open Matrix in
theorem pow_four_of_det_scalar {K : Type} [Field K] {c : Kˣ}
    (h : ((GeneralLinearGroup.scalar (Fin 4) c : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K).det =
      1) : c ^ 4 = 1 := by
  have h' : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 4) c) = 1 :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, h, Units.val_one])
  rwa [GeneralLinearGroup.det_scalar, Fintype.card_fin] at h'

open Matrix in
theorem quad_mulVec_of_mem_closure {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {Q₀ : (ι → K) → K} {A : GL ι K}
    (hA : A ∈ Subgroup.closure {A : GL ι K | ∀ v, Q₀ ((A : Matrix ι ι K) *ᵥ v) = Q₀ v}) :
    ∀ v, Q₀ ((A : Matrix ι ι K) *ᵥ v) = Q₀ v := by
  induction hA using Subgroup.closure_induction with
  | mem A hA => exact hA
  | one => intro v; simp
  | mul A B _ _ hA hB => intro v; rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  | inv A _ hA =>
    intro v
    have h := hA ((↑(A⁻¹) : Matrix ι ι K) *ᵥ v)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
    exact h.symm

theorem s16t3_card_GL_two {k : Type} [Field k] [Finite k] (hk : Nat.card k = 2) :
    Nat.card (GL (Fin 2) k) = 6 := by
  have := Fintype.ofFinite k
  have hk' : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card, hk]
  rw [Matrix.card_GL_field, hk', Fin.prod_univ_two]
  norm_num

theorem scalar_injective_two {F : Type} [Field F] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ →* GL (Fin 2) F) := by
  intro u v h
  have h6 := congrArg (fun x : GL (Fin 2) F => x.val 0 0) h
  apply Units.ext
  simpa using h6

open scoped commutatorElement Matrix in
theorem sec52b_GL_mulVec_inv {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : GL ι K) (x : ι → K) :
    (a : Matrix ι ι K) *ᵥ (((a⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec]
  have h : (a : Matrix ι ι K) * ((a⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h, Matrix.one_mulVec]

theorem span_eq_top_of_trace_orth {k : Type} [Field k] (h3 : (3 : k) ≠ 0) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = 9) (e : ι → GL (Fin 3) k)
    (htr : ∀ i j, i ≠ j →
      Matrix.trace ((e i : Matrix (Fin 3) (Fin 3) k) * (((e j)⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) = 0) :
    Submodule.span k (Set.range fun i => (e i : Matrix (Fin 3) (Fin 3) k)) = ⊤ := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine LinearIndependent.span_eq_top_of_card_eq_finrank ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (fun M => Matrix.trace (M * (((e j)⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) hg
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, zero_mul,
      Matrix.trace_zero] at h
    rw [Finset.sum_eq_single j] at h
    · have h1 : ((e j : Matrix (Fin 3) (Fin 3) k) * (((e j)⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1] at h
      simp at h
      exact h.resolve_right h3
    · intro i _ hij
      rw [htr i j hij, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [hι, Module.finrank_matrix]
    simp

open Matrix in
theorem toLin_val_apply {L' : Type} [Field L'] {n' : ℕ} (g : GL (Fin n') L') (x : Fin n' → L') :
    (Matrix.GeneralLinearGroup.toLin g).val x = (g : Matrix (Fin n') (Fin n') L') *ᵥ x :=
  rfl

open scoped MatrixGroups in
theorem trace_conj_sl2 {F : Type*} [Field F] (P M : SL(2, F)) :
    Matrix.trace ((P * M * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

section

open Equiv
variable {K : Type*} [Field K]

theorem trace_mul_add_trace_mul_inv (x y : Matrix.SpecialLinearGroup (Fin 2) K) :
    Matrix.trace ((x * y : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) +
      Matrix.trace ((x * y⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (x : Matrix (Fin 2) (Fin 2) K) *
        Matrix.trace (y : Matrix (Fin 2) (Fin 2) K) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  rw [Matrix.adjugate_fin_two, Matrix.eta_fin_two (x : Matrix (Fin 2) (Fin 2) K),
    Matrix.eta_fin_two (y : Matrix (Fin 2) (Fin 2) K)]
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

end

section

open Matrix
variable {F : Type*} [Field F]

theorem conj_mulVec (g d : GL (Fin 3) F) (w : Fin 3 → F) :
    ((g * d * g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *ᵥ
        ((g : Matrix (Fin 3) (Fin 3) F) *ᵥ w) =
      (g : Matrix (Fin 3) (Fin 3) F) *ᵥ ((d : Matrix (Fin 3) (Fin 3) F) *ᵥ w) := by
  have hig : ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
      (g : Matrix (Fin 3) (Fin 3) F) = 1 := Units.inv_mul g
  rw [Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hig,
    mul_one]

end

section

open Matrix
variable {F : Type*} [Field F] {n : ℕ}

theorem scalar_commute_n (c : Fˣ) (g : GL (Fin n) F) :
    Commute (Matrix.GeneralLinearGroup.scalar (Fin n) c) g := by
  show _ * _ = _ * _
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
  exact Matrix.scalar_commute _ (fun r => Commute.all _ r) _

end

section

open Matrix
variable {F : Type} [Field F]

theorem conj_mul_conj (B : GL (Fin 4) F) (X Y : Matrix (Fin 4) (Fin 4) F) :
    (((B⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * X * (B : Matrix (Fin 4) (Fin 4) F)) *
        (((B⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * Y * (B : Matrix (Fin 4) (Fin 4) F)) =
      ((B⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (X * Y) * (B : Matrix (Fin 4) (Fin 4) F) := by
  simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]

theorem det_conj_val (P A : GL (Fin 4) F) :
    ((P⁻¹ * A * P : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F).det =
      (A : Matrix (Fin 4) (Fin 4) F).det := by
  have := Matrix.det_units_conj P⁻¹ (A : Matrix (Fin 4) (Fin 4) F)
  simpa using this

theorem det_ne_zero_GL (A : GL (Fin 3) F) : (A : Matrix (Fin 3) (Fin 3) F).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero

theorem det_scalar_units (c : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 3) c : GL (Fin 3) F) = c ^ 3 := by
  apply Units.ext
  simp

theorem mul_comm_of_diag {g h : GL (Fin 4) F} {ε δ : Fin 4 → F}
    (hg : (g : Matrix (Fin 4) (Fin 4) F) = diagonal ε) (hh : (h : Matrix (Fin 4) (Fin 4) F) = diagonal δ) :
    g * h = h * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hg, hh, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem neg_one_ne_one_gl2 (h2 : (2 : F) ≠ 0) : (-1 : GL (Fin 2) F) ≠ 1 := by
  intro h
  have := congrArg (fun x : GL (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp at this
  apply h2
  linear_combination -this

end

section

open Matrix
variable {F : Type} [Field F] (P : GL (Fin 4) F)

theorem coe_inv_mul : ((P⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (P : Matrix (Fin 4) (Fin 4) F) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem coe_mul_inv : (P : Matrix (Fin 4) (Fin 4) F) * ((P⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem det_scalar_val (c : Fˣ) :
    (((Matrix.GeneralLinearGroup.scalar (Fin 3) c : GL (Fin 3) F)) :
      Matrix (Fin 3) (Fin 3) F).det = (c : F) ^ 3 := by
  simp [Matrix.scalar_apply, Matrix.det_diagonal, pow_succ, mul_assoc]

end

section

open Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem trace_conj_SL (c B : SpecialLinearGroup (Fin 2) F) :
    ((c * B * c⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace =
      (B : Matrix (Fin 2) (Fin 2) F).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]

end

section

open Matrix
variable {K : Type*} [Field K]

theorem central_of_scalar {s : GL (Fin 3) K} {c : K}
    (hs : (s : Matrix (Fin 3) (Fin 3) K) = Matrix.scalar (Fin 3) c) (g : GL (Fin 3) K) :
    g * s = s * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hs]
  exact (Matrix.scalar_commute c (fun _ => Commute.all _ _) _).symm

theorem coe_scalar_smul (u : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      (u : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end

section

open Matrix
variable {K : Type*} [Field K] (P : GL (Fin 3) K)

theorem glInv_mulVec (v : Fin 3 → K) :
    ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ ((P : Matrix (Fin 3) (Fin 3) K) *ᵥ v) =
      v := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem gl_mulVec_inv (v : Fin 3 → K) :
    (P : Matrix (Fin 3) (Fin 3) K) *ᵥ (((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) =
      v := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

end

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem coe_scalarGL (u : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (u : K) • (1 : Matrix (Fin n) (Fin n) K) := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end

section

open Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gl_mulVec_inv_mulVec (g : GL ι K) (x : ι → K) :
    (g : Matrix ι ι K) *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem inv_mulVec_mulVec (g : GL ι K) (x : ι → K) :
    ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ ((g : Matrix ι ι K) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end

section

open Matrix
variable {K : Type} [Field K]

theorem burnsideF411a_det_map (τ : K ≃+* K) (A : GL (Fin 3) K) :
    GeneralLinearGroup.det (GeneralLinearGroup.map (τ : K →+* K) A) =
      Units.map (τ : K →* K) (GeneralLinearGroup.det A) := by
  exact GeneralLinearGroup.map_det (τ : K →+* K) A

theorem burnsideF411a_sp_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι] {A : GL ι K}
    {X Y : Matrix ι ι K}
    (h : (A : Matrix ι ι K) * X * ((A⁻¹ : GL ι K) : Matrix ι ι K) = Y) :
    (A : Matrix ι ι K) * X = Y * (A : Matrix ι ι K) := by
  rw [← h, Matrix.mul_assoc _ ((A⁻¹ : GL ι K) : Matrix ι ι K), Units.inv_mul, Matrix.mul_one]

theorem coe_pow_three_eq_smul {g : GL (Fin 3) K} {u : Kˣ}
    (h : g ^ 3 = GeneralLinearGroup.scalar (Fin 3) u) :
    (g : Matrix (Fin 3) (Fin 3) K) ^ 3 = (u : K) • 1 := by
  rw [← Units.val_pow_eq_pow_val, h, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal]

theorem coe_scalar_mul_U3Three (c : Kˣ) (M : GL (Fin 3) K) :
    ((GeneralLinearGroup.scalar (Fin 3) c * M : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      (c : K) • (M : Matrix (Fin 3) (Fin 3) K) := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]

theorem commute_of_coe_diagonal {M N : GL (Fin 3) K} {d₁ d₂ : Fin 3 → K}
    (hM : (M : Matrix (Fin 3) (Fin 3) K) = diagonal d₁)
    (hN : (N : Matrix (Fin 3) (Fin 3) K) = diagonal d₂) : M * N = N * M := by
  apply Units.ext
  simp only [Units.val_mul, hM, hN, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem conj_mem_range_toGL {m : ℕ} (x : GL (Fin m) K) {s : GL (Fin m) K}
    (hs : s ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin m) K →* GL (Fin m) K).range) :
    x * s * x⁻¹ ∈
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin m) K →* GL (Fin m) K).range := by
  rw [SpecialLinearGroup.range_toGL_eq_ker_det] at hs ⊢
  exact (MonoidHom.normal_ker _).conj_mem s hs x

theorem det_inv_conj (g x : GL (Fin 3) K) :
    GeneralLinearGroup.det (g⁻¹ * x * g) = GeneralLinearGroup.det x := by
  rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det g)⁻¹, inv_mul_cancel_right]

theorem eq_one_of_scalar_eq_one {ν : Kˣ} (h : Matrix.GeneralLinearGroup.scalar (Fin 3) ν = 1) : ν = 1 := by
  have := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 0 0) h
  simp at this
  exact this

theorem eq_one_of_scalar_mul_eq {ζ : Kˣ} {z : GL (Fin 3) K}
    (h : GeneralLinearGroup.scalar (Fin 3) ζ * z = z) : ζ = 1 := by
  have h2 : GeneralLinearGroup.scalar (Fin 3) ζ = 1 := by
    calc GeneralLinearGroup.scalar (Fin 3) ζ = GeneralLinearGroup.scalar (Fin 3) ζ * z * z⁻¹ :=
          by group
      _ = 1 := by rw [h, mul_inv_cancel]
  have h3 := congrArg (fun M : GL (Fin 3) K => (M : Matrix (Fin 3) (Fin 3) K) 0 0) h2
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Units.val_one, Matrix.one_apply_eq] at h3
  exact Units.ext h3

theorem even_of_skew (h2 : (2 : K) ≠ 0) {d : ℕ} {R S : GL (Fin d) K}
    (hSR : (S : Matrix (Fin d) (Fin d) K)ᵀ * R = (-1 : K) • ((R : Matrix (Fin d) (Fin d) K) * S)) :
    Even d := by
  by_contra hodd
  have hodd' : Odd d := Nat.not_even_iff_odd.1 hodd
  have e := congrArg Matrix.det hSR
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin,
    hodd'.neg_one_pow] at e
  have hS := (Matrix.isUnits_det_units S).ne_zero
  have hR := (Matrix.isUnits_det_units R).ne_zero
  have : (2 : K) * ((S : Matrix (Fin d) (Fin d) K).det * (R : Matrix (Fin d) (Fin d) K).det) =
      0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact h2 h
  · exact mul_ne_zero hS hR h

omit [Field K] in
theorem finrank_map_mulVecLin [Field K] (A : GL (Fin 3) K) (W : Submodule K (Fin 3 → K)) :
    Module.finrank K (W.map (Matrix.mulVecLin (A : Matrix (Fin 3) (Fin 3) K))) =
      Module.finrank K W := by
  have hinj : Function.Injective (Matrix.mulVecLin (A : Matrix (Fin 3) (Fin 3) K)) := by
    exact Matrix.mulVec_injective_iff_isUnit.2 A.isUnit
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W)).symm

theorem gl_inv_mul (A : GL (Fin 3) K) :
    ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (A : Matrix (Fin 3) (Fin 3) K) = 1 :=
  Units.inv_mul A

theorem gl_scalar_mulVec {d : ℕ} (a : Kˣ) (v : Fin d → K) :
    (Matrix.GeneralLinearGroup.scalar (Fin d) a : GL (Fin d) K).val *ᵥ v = (a : K) • v := by
  ext i
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem mem_center_of_commute_with_range_toGL {m : ℕ} {x : GL (Fin m) K}
    (hx : ∀ s ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin m) K →* GL (Fin m) K).range,
      x * s = s * x) : x ∈ Subgroup.center (GL (Fin m) K) := by
  refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (Matrix.mem_range_scalar_of_commute_transvectionStruct fun t => ?_)
  have h := congrArg (fun y : GL (Fin m) K => (y : Matrix (Fin m) (Fin m) K))
    (hx (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection t.hij t.c)) ⟨_, rfl⟩)
  rw [Units.val_mul, Units.val_mul] at h
  exact h.symm

theorem mul_eq_of_phi {A : GL (Fin 3) K} {X Y : Matrix (Fin 3) (Fin 3) K}
    (h : (A : Matrix (Fin 3) (Fin 3) K) * X * ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      Y) :
    (A : Matrix (Fin 3) (Fin 3) K) * X = Y * (A : Matrix (Fin 3) (Fin 3) K) := by
  rw [← h, Matrix.mul_assoc _ ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K), Units.inv_mul,
    Matrix.mul_one]

theorem pow_four_eq_one_of_scalar_mem_ker {u : Kˣ}
    (hu : GeneralLinearGroup.scalar (Fin 4) u ∈ (GeneralLinearGroup.det : GL (Fin 4) K →* Kˣ).ker) :
    u ^ 4 = 1 := by
  have h := congrArg Units.val (MonoidHom.mem_ker.mp hu)
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Units.val_one] at h
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h)

theorem scalar_apply_self (l : Kˣ) (i : Fin 3) :
    ((GeneralLinearGroup.scalar (Fin 3) l : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) i i = l := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]

theorem t148_conj_pow (g x : GL (Fin 3) K) (n : ℕ) : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
  have h := (MulAut.conj g⁻¹).toMonoidHom.map_pow x n
  simpa [MulAut.conj_apply] using h.symm

theorem trace_conj_gl (H A : GL (Fin 3) K) :
    ((H * A * H⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).trace =
      (A : Matrix (Fin 3) (Fin 3) K).trace := by
  rw [Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj H _

end

section

open Matrix
variable {K : Type} [Field K] [Finite K]

theorem card_GL_eq_mul_card_SL (n : ℕ) [NeZero n] :
    Nat.card (GL (Fin n) K) = (Nat.card K - 1) * Nat.card (Matrix.SpecialLinearGroup (Fin n) K) := by
  have : Fintype K := Fintype.ofFinite K
  rw [Matrix.card_SL_field, Matrix.card_GL_field, ← Nat.card_eq_fintype_card]
  have hdvd : Nat.card K - 1 ∣ ∏ i : Fin n, (Nat.card K ^ n - Nat.card K ^ (i : ℕ)) := by
    have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
      Finset.mem_univ _
    refine (?_ : Nat.card K - 1 ∣ Nat.card K ^ n - Nat.card K ^ ((⟨0, _⟩ : Fin n) : ℕ)).trans
      (Finset.dvd_prod_of_mem (fun i : Fin n => Nat.card K ^ n - Nat.card K ^ (i : ℕ)) h0)
    have := Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 n
    simpa using this
  rw [Nat.mul_div_cancel' hdvd]

omit [Finite K] in
theorem ivk95l_scalar_eq_one {s : ℕ} (hs : 1 ≤ s) {c : Kˣ}
    (h : GeneralLinearGroup.scalar (Fin s) c = 1) : c = 1 := by
  have h1 := congrArg (fun M : GL (Fin s) K => (M : Matrix (Fin s) (Fin s) K) ⟨0, hs⟩ ⟨0, hs⟩) h
  apply Units.ext
  simpa using h1

omit [Finite K] in
theorem le_ker_det_of_perfect {κ : Type} [Fintype κ] [DecidableEq κ] {P : Subgroup (GL κ K)}
    (hP : ⁅P, P⁆ = P) : P ≤ (Matrix.GeneralLinearGroup.det (n := κ) (R := K)).ker := by
  rw [← hP, Subgroup.commutator_le]
  intro g _ h _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
  simp

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem det_toGL (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 := by
  apply Units.ext
  simp

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem coe_map_GL (σ : K →+* K) (A : GL (Fin n) K) :
    ((GeneralLinearGroup.map σ A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (A : Matrix (Fin n) (Fin n) K).map σ := rfl

theorem det_coe_scalar (c : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
      (c : K) ^ n := by
  rw [GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem det_map_gl (σ : K ≃+* K) (B : GL (Fin n) K) :
    GeneralLinearGroup.det (GeneralLinearGroup.map (σ : K →+* K) B) =
      Units.map (σ : K →* K) (GeneralLinearGroup.det B) := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, Units.coe_map, GeneralLinearGroup.val_det_apply]
  change Matrix.det ((σ : K →+* K).mapMatrix (B : Matrix (Fin n) (Fin n) K)) = _
  rw [← RingHom.map_det]
  rfl

theorem gl_eq_of_mulVec_eq {g g' : GL (Fin n) K}
    (H : ∀ x, (g : Matrix (Fin n) (Fin n) K) *ᵥ x = (g' : Matrix (Fin n) (Fin n) K) *ᵥ x) :
    g = g' :=
  Units.ext (Matrix.mulVecLin_injective (LinearMap.ext fun x => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, H]))

theorem mulVec_inv_mulVec (g : GL (Fin n) K) (v : Fin n → K) :
    (g : Matrix (Fin n) (Fin n) K) *ᵥ (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

theorem val_scalar_mul_eq_smul (c : Kˣ) (g : GL (Fin n) K) :
    ((GeneralLinearGroup.scalar (Fin n) c * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (c : K) • (g : Matrix (Fin n) (Fin n) K) := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_eq_diagonal_mul]

end

section

open Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem det_ne_zero_of_gl (A : GL (Fin r) K) : (A : Matrix (Fin r) (Fin r) K).det ≠ 0 :=
  (isUnits_det_units A).ne_zero

end

section

open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_val (c : Kˣ) :
    ((Matrix.GeneralLinearGroup.scalar ι c : GL ι K) : Matrix ι ι K) =
      (c : K) • (1 : Matrix ι ι K) := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.GeneralLinearGroup.scalar, hij]

end

section

open Matrix
variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Subgroup (GL ι L)} {b : Module.Basis ι L (ι → L)} {d : GL ι L → ι → L}

theorem repr_mulVec_eigen (hb : ∀ x ∈ E, ∀ a, (x : Matrix ι ι L) *ᵥ b a = d x a • b a)
    {x : GL ι L} (hx : x ∈ E) (v : ι → L) (a : ι) :
    b.repr ((x : Matrix ι ι L) *ᵥ v) a = d x a * b.repr v a := by
  have h : (b.coord a).comp (Matrix.toLin' (x : Matrix ι ι L)) = d x a • b.coord a := by
    refine b.ext fun a' => ?_
    rw [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, hb x hx a', LinearMap.smul_apply, map_smul]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with haa
    · rw [haa]
    · simp
  have := LinearMap.congr_fun h v
  rwa [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.coord_apply, smul_eq_mul] at this

end

section

open Matrix
variable {d : ℕ} {K : Type} [Field K]

theorem ne_zero_of_diagonal {D : GL (Fin d) K} {t : Fin d → K}
    (hD : (D : Matrix (Fin d) (Fin d) K) = diagonal t) (i : Fin d) : t i ≠ 0 := by
  intro h0
  have hu := Matrix.isUnits_det_units D
  rw [hD, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h0] at hu
  exact not_isUnit_zero hu

end

section

open Matrix
variable {k : Type} [Field k]

theorem eq_scalar_of_conj_eq_scalar {P A : GL (Fin 3) k} {c : kˣ}
    (h : P * A * P⁻¹ = GeneralLinearGroup.scalar (Fin 3) c) :
    A = GeneralLinearGroup.scalar (Fin 3) c := by
  calc A = P⁻¹ * (P * A * P⁻¹) * P := by group
    _ = P⁻¹ * (GeneralLinearGroup.scalar (Fin 3) c * P) := by rw [h, mul_assoc]
    _ = GeneralLinearGroup.scalar (Fin 3) c := by
        rw [GeneralLinearGroup.scalar_commute c P, ← mul_assoc, inv_mul_cancel, one_mul]

theorem gl_ne_zero (g : GL (Fin 3) k) : (g : Matrix (Fin 3) (Fin 3) k) ≠ 0 := fun h =>
  Matrix.GeneralLinearGroup.det_ne_zero g (by rw [h]; simp)

end

section

open Matrix
variable {n : ℕ} {K : Type} [Field K]

end

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem scalar_apply_ne {u : Kˣ} {i j : ι} (h : i ≠ j) :
    ((Matrix.GeneralLinearGroup.scalar ι u : GL ι K) : Matrix ι ι K) i j = 0 := by
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h]

end

section

open Matrix Module
variable {K : Type*} [Field K] {n : ℕ}

theorem finrank_map_mulVecLin_gl (A : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    finrank K (W.map (mulVecLin (A : Matrix (Fin n) (Fin n) K))) = finrank K W := by
  have hinj : Function.Injective (mulVecLin (A : Matrix (Fin n) (Fin n) K)) :=
    Matrix.mulVec_injective_iff_isUnit.2 A.isUnit
  exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm

end

section

open Module Matrix
variable {n : ℕ} {F : Type} [Field F]

theorem commute_toLin'_of_mul_eq {R S : GL (Fin n) F} (hRS : R * S = S * R) :
    Commute (Matrix.toLin' (R : Matrix (Fin n) (Fin n) F))
      (Matrix.toLin' (S : Matrix (Fin n) (Fin n) F)) := by
  have h := congrArg (fun T : GL (Fin n) F => Matrix.toLin' (T : Matrix (Fin n) (Fin n) F)) hRS
  simp only [Units.val_mul, Matrix.toLin'_apply', Matrix.mulVecLin_mul] at h
  exact h

end

section

open Polynomial Module Matrix
variable {n : ℕ} {p : ℕ} {F : Type} [Field F]

theorem aeval_pow_sub_C_eq_zero {R : GL (Fin n) F} {c : Fˣ}
    (hR : R ^ p = GeneralLinearGroup.scalar (Fin n) c) :
    aeval (Matrix.toLin' (R : Matrix (Fin n) (Fin n) F)) (X ^ p - C (c : F)) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, Matrix.toLin'_apply', ← Matrix.mulVecLin_pow, ← Units.val_pow_eq_pow_val, hR]
  ext v i
  by_cases hi : i = v <;> simp [hi]

end

section

open Subgroup
variable {F : Type} [Field F]

theorem nbfus_det_conj (P W : GL (Fin 4) F) :
    ((P * W * P⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F).det =
      (W : Matrix (Fin 4) (Fin 4) F).det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
    map_mul, map_mul, map_inv]
  congr 1
  exact mul_inv_cancel_comm _ _

end

section

open Subgroup Matrix
variable {K : Type} [Field K]

theorem toGL_conj_mem {s : ℕ} (g : GL (Fin s) K) (w : SpecialLinearGroup (Fin s) K) :
    ∃ w' : SpecialLinearGroup (Fin s) K,
      Matrix.SpecialLinearGroup.toGL w' = g * Matrix.SpecialLinearGroup.toGL w * g⁻¹ := by
  have hN : (Matrix.SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin s) K →* GL (Fin s) K).range.Normal := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    infer_instance
  exact hN.conj_mem _ ⟨w, rfl⟩ g

end

section

open Subgroup Matrix
variable {n : ℕ} {K : Type} [Field K] {A : SpecialLinearGroup (Fin n) K}

theorem toGL_mem_centralizer {H : SpecialLinearGroup (Fin n) K}
    (hH : H ∈ Subgroup.centralizer ({A} : Set (SpecialLinearGroup (Fin n) K))) :
    SpecialLinearGroup.toGL H ∈
      Subgroup.centralizer ({SpecialLinearGroup.toGL A} : Set (GL (Fin n) K)) := by
  have hH' : Commute H A := Subgroup.mem_centralizer_singleton_iff.mp hH
  exact Subgroup.mem_centralizer_singleton_iff.mpr (hH'.map SpecialLinearGroup.toGL)

end

section

open scoped Matrix
variable {F : Type} [Field F]

theorem glScalar_neg_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    (((Matrix.GeneralLinearGroup.scalar ι (-1 : Fˣ) : GL ι F)) : Matrix ι ι F) = -1 := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, map_neg, map_one]

end

section

open scoped Matrix MatrixGroups
variable {F : Type} [Field F]

theorem det_gl_mul (X Y : GL (Fin 2) F) :
    ((X * Y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      (X : Matrix (Fin 2) (Fin 2) F).det * (Y : Matrix (Fin 2) (Fin 2) F).det := by
  rw [Units.val_mul, Matrix.det_mul]

theorem det_inv_gl (X : GL (Fin 2) F) :
    ((X⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      ((X : Matrix (Fin 2) (Fin 2) F).det)⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end

section

open scoped MatrixGroups
open Matrix
variable {E : Type} [Field E]

theorem toGL_injective_SL {n : ℕ} :
    Function.Injective (Matrix.SpecialLinearGroup.toGL : SL(n, E) →* GL (Fin n) E) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : GL (Fin n) E => (u : Matrix (Fin n) (Fin n) E)) h)

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type*} [Field F]

theorem det_eq_neg_one {A : GL (Fin 2) F} (hA : A * A = 1)
    (hA1 : A ≠ 1) (hA2 : A ≠ -1) : (A : Matrix (Fin 2) (Fin 2) F).det = -1 := by
  have hM : (A : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) = 1 :=
    congrArg Units.val hA
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  have e11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [det_fin_two]
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  by_cases hs : a + d = 0
  · have hd : d = -a := by linear_combination hs
    rw [hd]
    linear_combination -e00
  · exfalso
    have hb : b = 0 := (mul_eq_zero.mp (by linear_combination e01 : b * (a + d) = 0)).resolve_right
      hs
    have hc : c = 0 := (mul_eq_zero.mp (by linear_combination e10 : c * (a + d) = 0)).resolve_right
      hs
    rw [hb, hc] at e00 e11
    have had : a = d := by
      have h1 : (a - d) * (a + d) = 0 := by linear_combination e00 - e11
      linear_combination (mul_eq_zero.mp h1).resolve_right hs
    have ha : a = 1 ∨ a = -1 := by
      have h1 : (a - 1) * (a + 1) = 0 := by linear_combination e00
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    rcases ha with ha | ha
    · apply hA1
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at ha hb hc had ⊢ <;>
        simp_all
    · apply hA2
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at ha hb hc had ⊢ <;>
        simp_all

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type*} [Field F] {n : ℕ}

theorem unit_inv_mul (g : GL (Fin n) F) :
    ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem unit_mul_inv (g : GL (Fin n) F) :
    (g : Matrix (Fin n) (Fin n) F) * ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F]

theorem sl2_sq (M : SL(2, F)) :
    (M : Matrix (Fin 2) (Fin 2) F) * M =
      (M : Matrix (Fin 2) (Fin 2) F).trace • (M : Matrix (Fin 2) (Fin 2) F) - 1 := by
  have hd := M.2
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | linear_combination -hd | ring

theorem trace_conj_GL (c : GL (Fin 3) F) (M : Matrix (Fin 3) (Fin 3) F) :
    ((c : Matrix (Fin 3) (Fin 3) F) * M * ((c⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)).trace =
      M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

theorem glInv_mul (P : GL (Fin 2) K) :
    ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * (P : Matrix (Fin 2) (Fin 2) K) = 1 :=
  Units.inv_mul P

theorem km4_scalar_comm (c : Kˣ) (B : GL (Fin 3) K) :
    GeneralLinearGroup.scalar (Fin 3) c * B = B * GeneralLinearGroup.scalar (Fin 3) c :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_scalar]
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)

theorem mul_glInv (P : GL (Fin 2) K) :
    (P : Matrix (Fin 2) (Fin 2) K) * ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 :=
  Units.mul_inv P

theorem trace_eq_neg_one {A : SL(2, K)} (hA3 : A ^ 3 = 1) (hA1 : A ≠ 1) :
    (A : Matrix (Fin 2) (Fin 2) K).trace = -1 := by
  obtain ⟨a, b, c, e, hM⟩ : ∃ a b c e : K, (A : Matrix (Fin 2) (Fin 2) K) = !![a, b; c, e] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  have hdet : a * e - b * c = 1 := by
    have h := A.det_coe
    rwa [hM, Matrix.det_fin_two_of] at h
  have h3 : (A : Matrix (Fin 2) (Fin 2) K) * A * A = 1 := by
    have h := congrArg (fun B : SL(2, K) => (B : Matrix (Fin 2) (Fin 2) K)) hA3
    simpa only [pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_one] using h
  rw [hM] at h3
  have e00 : (a * a + b * c) * a + (a * b + b * e) * c = 1 := by
    have h := congrFun (congrFun h3 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e01 : (a * a + b * c) * b + (a * b + b * e) * e = 0 := by
    have h := congrFun (congrFun h3 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e10 : (c * a + e * c) * a + (c * b + e * e) * c = 0 := by
    have h := congrFun (congrFun h3 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e11 : (c * a + e * c) * b + (c * b + e * e) * e = 1 := by
    have h := congrFun (congrFun h3 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  rw [hM, Matrix.trace_fin_two_of]
  have hb : b * ((a + e) ^ 2 - 1) = 0 := by linear_combination e01 + b * hdet
  have hc : c * ((a + e) ^ 2 - 1) = 0 := by linear_combination e10 + c * hdet
  have ha : a * ((a + e) ^ 2 - 1) - (a + e) = 1 := by
    linear_combination e00 + (2 * a + e) * hdet
  have he : e * ((a + e) ^ 2 - 1) - (a + e) = 1 := by
    linear_combination e11 + (a + 2 * e) * hdet
  by_contra ht
  have hsq : (a + e) ^ 2 - 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub] at ha
    exact ht (by linear_combination -ha)
  have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hsq
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hsq
  have hae : a = e := by
    have h1 : (a - e) * ((a + e) ^ 2 - 1) = 0 := by linear_combination ha - he
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hsq)
  have hcub : (a - 1) * (2 * a + 1) ^ 2 = 0 := by
    rw [← hae] at ha
    linear_combination ha
  rcases mul_eq_zero.mp hcub with h1 | h1
  · apply hA1
    apply Subtype.ext
    rw [hM, ← hae, sub_eq_zero.mp h1, hb0, hc0]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have h2 : 2 * a + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
    exact ht (by linear_combination h2 - hae)

end

section

open scoped MatrixGroups
open Matrix
variable {k : Type*} [Field k]

theorem det_ne_zero_of_GL (g : GL (Fin 2) k) : (g : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by
  rw [← GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

theorem spEnd_eq_one_of_mul_self_of_commute [CharP F 2] {g h : SL(2, F)}
    (htr : (g : Matrix (Fin 2) (Fin 2) F).trace ≠ 0) (hgh : h * g = g * h) (hh : h * h = 1) :
    h = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hM : (h : Matrix (Fin 2) (Fin 2) F) * h = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hh, Matrix.SpecialLinearGroup.coe_one]
  have hC : (h : Matrix (Fin 2) (Fin 2) F) * g = g * h := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hgh, Matrix.SpecialLinearGroup.coe_mul]
  have hdet : (h : Matrix (Fin 2) (Fin 2) F).det = 1 := Matrix.SpecialLinearGroup.det_coe h
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have e00 := congrFun (congrFun hM 0) 0
  have e11 := congrFun (congrFun hM 1) 1
  have c01 := congrFun (congrFun hC 0) 1
  have c10 := congrFun (congrFun hC 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e00 e11 c01 c10
  have hps : ((h : Matrix (Fin 2) (Fin 2) F) 0 0 - (h : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 = 0 := by
    linear_combination e00 + e11 - 2 * hdet -
      2 * (h : Matrix (Fin 2) (Fin 2) F) 0 1 * (h : Matrix (Fin 2) (Fin 2) F) 1 0 * h2
  have hpeq : (h : Matrix (Fin 2) (Fin 2) F) 0 0 = (h : Matrix (Fin 2) (Fin 2) F) 1 1 :=
    sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hps)
  have hq : (h : Matrix (Fin 2) (Fin 2) F) 0 1 *
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 + (g : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
    linear_combination c01 - (g : Matrix (Fin 2) (Fin 2) F) 0 1 * hpeq +
      (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (h : Matrix (Fin 2) (Fin 2) F) 0 1 * h2
  have hr : (h : Matrix (Fin 2) (Fin 2) F) 1 0 *
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0 + (g : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
    linear_combination c10 + (g : Matrix (Fin 2) (Fin 2) F) 1 0 * hpeq +
      (g : Matrix (Fin 2) (Fin 2) F) 1 1 * (h : Matrix (Fin 2) (Fin 2) F) 1 0 * h2
  have hq0 := (mul_eq_zero.mp hq).resolve_right htr
  have hr0 := (mul_eq_zero.mp hr).resolve_right htr
  have hp1 : (h : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
    have hsq : ((h : Matrix (Fin 2) (Fin 2) F) 0 0 + 1) ^ 2 = 0 := by
      linear_combination hdet + (h : Matrix (Fin 2) (Fin 2) F) 0 0 * hpeq +
        (h : Matrix (Fin 2) (Fin 2) F) 1 0 * hq0 + ((h : Matrix (Fin 2) (Fin 2) F) 0 0 + 1) * h2
    have h0 := (pow_eq_zero_iff two_ne_zero).mp hsq
    rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h0
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hp1
  · simpa using hq0
  · simpa using hr0
  · simpa [← hpeq] using hp1

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

theorem gl_diag_comm {A B : GL (Fin 3) K} (hA : (A : Matrix (Fin 3) (Fin 3) K).IsDiag)
    (hB : (B : Matrix (Fin 3) (Fin 3) K).IsDiag) : A * B = B * A := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← hA.diagonal_diag, ← hB.diagonal_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem det_comm_gl2 (a b : GL (Fin 2) F) :
    ((⁅a, b⁆ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
  have h : Matrix.GeneralLinearGroup.det ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have := congrArg (fun u : Fˣ => (u : F)) h
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at this
  exact this

theorem det_neg_one_gl2 : (((-1 : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
  simp [Matrix.det_neg]

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem transpose_inv_of_symm {A : GL (Fin 4) F} (hA : (A : Matrix (Fin 4) (Fin 4) F)ᵀ = A) :
    (((A⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))ᵀ =
      ((A⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) := by
  rw [Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, hA]

end

section

open scoped MatrixGroups commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem apply_self_ne_zero_of_isDiag {x : GL (Fin 3) K}
    (hx : ((x : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).IsDiag) (a : Fin 3) :
    (x : Matrix (Fin 3) (Fin 3) K) a a ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero x
  rw [← hx.diagonal_diag, Matrix.det_diagonal] at h
  exact Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)

end

section

open scoped MatrixGroups commutatorElement
variable {F : Type*} [Field F]

theorem sl2_sq_eq (A : SL(2, F)) :
    (A : Matrix (Fin 2) (Fin 2) F) * A =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) • (A : Matrix (Fin 2) (Fin 2) F) - 1 := by
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

end

section

open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

theorem card_GL_two [Finite F] :
    Nat.card (GL (Fin 2) F) = (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Matrix.card_GL_field, Fin.prod_univ_two, Nat.card_eq_fintype_card (α := F)]
  simp

set_option linter.unusedSectionVars false in
theorem trace_inv_sl2 (A : SL(2, F)) :
    ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace =
      (A : Matrix (Fin 2) (Fin 2) F).trace := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

end

section

open scoped commutatorElement
open Matrix
variable {E : Type} [Field E]

theorem mulVec_ne_zero (g : GL (Fin 3) E) {x : Fin 3 → E} (hx : x ≠ 0) :
    (g : Matrix (Fin 3) (Fin 3) E) *ᵥ x ≠ 0 := by
  intro h
  apply hx
  have h2 := congrArg (fun w => ((g⁻¹ : GL (Fin 3) E) : Matrix (Fin 3) (Fin 3) E) *ᵥ w) h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using h2

end

section

open scoped commutatorElement
open Matrix
variable {F : Type*} [Field F]

theorem coe_scalar_eq_smul_one (u : Fˣ) :
    ((GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      = (u : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem coe_scalar_mul_four (lam : Fˣ) (A : GL (Fin 4) F) :
    ((GeneralLinearGroup.scalar (Fin 4) lam * A : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
      (lam : F) • (A : Matrix (Fin 4) (Fin 4) F) := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, smul_eq_diagonal_mul]
  rfl

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F] [Finite F]

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem commute_scalar_left (c : Kˣ) (g : GL (Fin 3) K) :
    Commute (Matrix.GeneralLinearGroup.scalar (Fin 3) c) g :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_scalar]
    exact (Matrix.scalar_commute (c : K) (fun _ => Commute.all _ _) _).eq)

theorem diag_ne_zero_of_mul_eq {B x : GL (Fin 3) K} {d : Fin 3 → K}
    (hxd : (x : Matrix (Fin 3) (Fin 3) K) * (B : Matrix (Fin 3) (Fin 3) K) =
      (B : Matrix (Fin 3) (Fin 3) K) * Matrix.diagonal d) : ∀ k, d k ≠ 0 := by
  have h1 := congrArg Matrix.det hxd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
  have hB := GeneralLinearGroup.det_ne_zero B
  have hx := GeneralLinearGroup.det_ne_zero x
  have h2 : (x : Matrix (Fin 3) (Fin 3) K).det = ∏ k, d k := by
    apply mul_right_cancel₀ hB
    rw [h1, mul_comm]
  intro k hk
  apply hx
  rw [h2]
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

end

section

open scoped commutatorElement Matrix
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
theorem gl_mul_inv (g : GL (Fin 3) F) :
    (g : Matrix (Fin 3) (Fin 3) F) * ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end

section

variable {F : Type} [Field F]

theorem eq_one_of_fix {g : GL (Fin 3) F}
    (h : ∀ x : Fin 3 → F, (g : Matrix (Fin 3) (Fin 3) F).mulVec x = x) : g = 1 := by
  have hm : (g : Matrix (Fin 3) (Fin 3) F) = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_one]
    exact LinearMap.ext fun x => by rw [Matrix.mulVecLin_apply, h x, LinearMap.id_apply]
  exact Units.ext hm

end

section

variable {K : Type} [Field K]

theorem det_inv_mul_mul (P t : GL (Fin 3) K) :
    ((P⁻¹ * t * P : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det =
      (t : Matrix (Fin 3) (Fin 3) K).det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
    ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

end

section

variable {d : ℕ} {k : Type} [Field k]

theorem scalar_injective_of_pos (hd : 1 ≤ d) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin d) (R := k)) := by
  intro a b h
  have := congrArg (fun g : GL (Fin d) k => (g : Matrix (Fin d) (Fin d) k) ⟨0, hd⟩ ⟨0, hd⟩) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at this
  exact Units.ext this

end

section

variable {p : ℕ} {F : Type} [Field F]

end

section

universe u

theorem GL_one_comm {R : Type*} [CommRing R] (a b : GL (Fin 1) R) : a * b = b * a := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

lemma adjoin_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S), ∀ b ∈ Algebra.adjoin F (Units.val '' S),
      Commute a b := by
  intro a ha b hb
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb ?_
  rintro x ⟨s, hs, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm
  rintro y ⟨s', hs', rfl⟩
  exact (hS s hs s' hs').units_val

theorem block_mul {d : ℕ} {F : Type} [Field F] {I : Finset (Fin d)} {g h : GL (Fin d) F}
    (hg : ∀ i j, (i ∉ I ∨ j ∉ I) →
      (g : Matrix (Fin d) (Fin d) F) i j = if i = j then 1 else 0)
    (hh : ∀ i j, (i ∉ I ∨ j ∉ I) →
      (h : Matrix (Fin d) (Fin d) F) i j = if i = j then 1 else 0) :
    ∀ i j, (i ∉ I ∨ j ∉ I) →
      ((g * h : GL (Fin d) F) : Matrix (Fin d) (Fin d) F) i j = if i = j then 1 else 0 := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply]
  by_cases hi : i ∈ I
  · have hj : j ∉ I := by rcases hij with h | h; exact absurd hi h; exact h
    rw [Finset.sum_eq_single j]
    · rw [hh j j (Or.inr hj), ite_eq_left rfl, mul_one]
      exact hg i j (Or.inr hj)
    · intro b _ hbj
      rw [hh b j (Or.inr hj)]
      simp [hbj]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · rw [Finset.sum_eq_single i]
    · rw [hg i i (Or.inl hi), ite_eq_left rfl, one_mul]
      exact hh i j (Or.inl hi)
    · intro b _ hbi
      rw [hg i b (Or.inl hi)]
      simp [show i ≠ b from fun h => hbi h.symm]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot

open scoped commutatorElement in
open Matrix in
lemma bmSTS_hCa {m' : ℕ} {F : Type} [Field F] (M : GL (Fin m') F) (x : Fin m' → F) :
    (M : Matrix (Fin m') (Fin m') F) *ᵥ
      (((M⁻¹ : GL (Fin m') F) : Matrix (Fin m') (Fin m') F) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

lemma bmsdm_mem_adjoin_commute {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (s : GL ι F) (hs : s ∈ S) (a : Matrix ι ι F)
    (ha : a ∈ Algebra.adjoin F (Units.val '' S)) :
    (s : Matrix ι ι F) * a = a * (s : Matrix ι ι F) := by
  have hgen : Units.val '' S ⊆ Subalgebra.centralizer F {(s : Matrix ι ι F)} := by
    intro y hy
    change y ∈ Subalgebra.centralizer F {(s : Matrix ι ι F)}
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rcases hy with ⟨t, ht, rfl⟩
    have hm : (s : Matrix ι ι F) * (t : Matrix ι ι F) =
        (t : Matrix ι ι F) * (s : Matrix ι ι F) := by
      simpa only [Units.val_mul] using congrArg (fun u : GL ι F => (u : Matrix ι ι F))
        (hS s hs t ht).eq
    exact hm
  have hA : Algebra.adjoin F (Units.val '' S) ≤
      Subalgebra.centralizer F {(s : Matrix ι ι F)} :=
    Algebra.adjoin_le hgen
  exact (Subalgebra.mem_centralizer_iff F).mp (hA ha) (s : Matrix ι ι F) (Set.mem_singleton _)

theorem card_generalLinearGroup_eq_card_GL (K W : Type) [Field K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] :
    Nat.card (LinearMap.GeneralLinearGroup K W) =
      Nat.card (GL (Fin (Module.finrank K W)) K) :=
  Nat.card_congr (Units.mapEquiv
    (LinearMap.toMatrixAlgEquiv (Module.finBasis K W)).toRingEquiv.toMulEquiv).toEquiv

lemma cc_hpair {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (S : Set (GL ι F)) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    ∀ x ∈ Units.val '' S, ∀ y ∈ Units.val '' S, x * y = y * x := by
  intro x hx y hy
  rcases hx with ⟨s, hs, rfl⟩
  rcases hy with ⟨s', hs', rfl⟩
  simpa only [Units.val_mul] using congrArg (fun u : GL ι F => (u : Matrix ι ι F))
    (hS s hs s' hs')

lemma cc_mem_adjoin_commute {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι]
    [Field F] (j : U →* GL ι F) (S : Set (GL ι F))
    (x : U) (hx : x ∈ (Subgroup.centralizer S).comap j) :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S),
      (j x : Matrix ι ι F) * a = a * (j x : Matrix ι ι F) := by
  have hgen : Units.val '' S ⊆ Subalgebra.centralizer F {(j x : Matrix ι ι F)} := by
    intro y hy
    change y ∈ Subalgebra.centralizer F {(j x : Matrix ι ι F)}
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rcases hy with ⟨t, ht, rfl⟩
    have hmem := (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp hx)) t ht
    have hm : (t : Matrix ι ι F) * (j x : Matrix ι ι F) =
        (j x : Matrix ι ι F) * (t : Matrix ι ι F) := by
      simpa only [Units.val_mul] using congrArg (fun u : GL ι F => (u : Matrix ι ι F)) hmem
    exact hm.symm
  have hA : Algebra.adjoin F (Units.val '' S) ≤ Subalgebra.centralizer F {(j x : Matrix ι ι F)} :=
    Algebra.adjoin_le hgen
  intro a ha
  exact (Subalgebra.mem_centralizer_iff F).mp (hA ha) (j x) (Set.mem_singleton _)

theorem coe_GLmap {n : ℕ} {K : Type} [Field K] (σ : K ≃+* K) (g : GL (Fin n) K) :
    ((Matrix.GeneralLinearGroup.map (σ : K →+* K) g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (g : Matrix (Fin n) (Fin n) K).map σ := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  rfl

theorem coe_inv_special {K : Type} [Field K]
    (P : Matrix.SpecialLinearGroup (Fin 3) K) :
    ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      ((P : Matrix (Fin 3) (Fin 3) K))⁻¹ := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  exact (Matrix.inv_eq_right_inv
    (by rw [Matrix.mul_adjugate, P.2, one_smul])).symm

lemma commute_adjoin {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} {T : GL ι F} (hT : T ∈ Subgroup.centralizer S)
    {ε : Matrix ι ι F} (hε : ε ∈ Algebra.adjoin F (Units.val '' S)) :
    (T : Matrix ι ι F) * ε = ε * (T : Matrix ι ι F) := by
  have hgen : (Units.val '' S : Set (Matrix ι ι F)) ⊆
      (Subalgebra.centralizer F ({(T : Matrix ι ι F)} : Set (Matrix ι ι F)) :
        Set (Matrix ι ι F)) := by
    rintro x ⟨s, hs, rfl⟩
    refine (Subalgebra.mem_centralizer_iff F).mpr ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact congrArg (fun u : GL ι F => (u : Matrix ι ι F))
      ((Subgroup.mem_centralizer_iff.mp hT) s hs).symm
  have hA : Algebra.adjoin F (Units.val '' S) ≤
      Subalgebra.centralizer F ({(T : Matrix ι ι F)} : Set (Matrix ι ι F)) :=
    Algebra.adjoin_le hgen
  exact (Subalgebra.mem_centralizer_iff F).mp (hA hε) (T : Matrix ι ι F)
    (Set.mem_singleton (T : Matrix ι ι F))

lemma commute_adjoin_of_commute_gens {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} {g : GL ι F}
    (hg : ∀ s ∈ S, (g : Matrix ι ι F) * (s : Matrix ι ι F) =
      (s : Matrix ι ι F) * (g : Matrix ι ι F)) :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S),
      (g : Matrix ι ι F) * a = a * (g : Matrix ι ι F) := by
  intro a ha
  refine Algebra.adjoin_induction
    (p := fun x _ => (g : Matrix ι ι F) * x = x * (g : Matrix ι ι F)) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨s, hs, rfl⟩
    exact hg s hs
  · intro r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

open scoped MatrixGroups in
open Matrix in
theorem commute_inv_mul_forms {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {M M' : Matrix σ σ K} (hdet : M.det ≠ 0) {h : GL σ K}
    (hM : (h : Matrix σ σ K)ᵀ * M * (h : Matrix σ σ K) = M)
    (hM' : (h : Matrix σ σ K)ᵀ * M' * (h : Matrix σ σ K) = M') :
    (h : Matrix σ σ K) * (M⁻¹ * M') = (M⁻¹ * M') * (h : Matrix σ σ K) := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  set H : Matrix σ σ K := (h : Matrix σ σ K) with hH
  set Hi : Matrix σ σ K := ((h⁻¹ : GL σ K) : Matrix σ σ K) with hHi
  have hHHi : H * Hi = 1 := by rw [hH, hHi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hHit : Hiᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, hHHi, Matrix.transpose_one]
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have s1 : M * H = Hiᵀ * M := by
    calc M * H = (Hiᵀ * Hᵀ) * M * H := by rw [hHit, Matrix.one_mul]
      _ = Hiᵀ * (Hᵀ * M * H) := by simp only [Matrix.mul_assoc]
      _ = Hiᵀ * M := by rw [hM]
  have s2 : M' * H = Hiᵀ * M' := by
    calc M' * H = (Hiᵀ * Hᵀ) * M' * H := by rw [hHit, Matrix.one_mul]
      _ = Hiᵀ * (Hᵀ * M' * H) := by simp only [Matrix.mul_assoc]
      _ = Hiᵀ * M' := by rw [hM']
  have s3 : H * M⁻¹ = M⁻¹ * Hiᵀ := by
    calc H * M⁻¹ = M⁻¹ * (M * H) * M⁻¹ := by
          rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
      _ = M⁻¹ * (Hiᵀ * M) * M⁻¹ := by rw [s1]
      _ = M⁻¹ * Hiᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hMN, Matrix.mul_one]
  calc H * (M⁻¹ * M') = (H * M⁻¹) * M' := by rw [Matrix.mul_assoc]
    _ = (M⁻¹ * Hiᵀ) * M' := by rw [s3]
    _ = M⁻¹ * (Hiᵀ * M') := by rw [Matrix.mul_assoc]
    _ = M⁻¹ * (M' * H) := by rw [s2]
    _ = (M⁻¹ * M') * H := by rw [Matrix.mul_assoc]

lemma cpG_inv_commute {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T : GL ι F) (ε : Matrix ι ι F)
    (hT : (T : Matrix ι ι F) * ε = ε * (T : Matrix ι ι F)) :
    (((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε =
      ε * (((T⁻¹ : GL ι F)) : Matrix ι ι F) := by
  have hTT : (T : Matrix ι ι F) * (((T⁻¹ : GL ι F)) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hT'T : (((T⁻¹ : GL ι F)) : Matrix ι ι F) * (T : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hL : (((T⁻¹ : GL ι F)) : Matrix ι ι F) * ((T : Matrix ι ι F) * ε) *
      (((T⁻¹ : GL ι F)) : Matrix ι ι F) =
      ε * (((T⁻¹ : GL ι F)) : Matrix ι ι F) := by
    calc (((T⁻¹ : GL ι F)) : Matrix ι ι F) * ((T : Matrix ι ι F) * ε) *
          (((T⁻¹ : GL ι F)) : Matrix ι ι F)
        = (((((T⁻¹ : GL ι F)) : Matrix ι ι F) * (T : Matrix ι ι F)) * ε) *
            (((T⁻¹ : GL ι F)) : Matrix ι ι F) := by rw [← Matrix.mul_assoc]
      _ = (1 : Matrix ι ι F) * ε * (((T⁻¹ : GL ι F)) : Matrix ι ι F) := by
            rw [hT'T]
      _ = ε * (((T⁻¹ : GL ι F)) : Matrix ι ι F) := by rw [Matrix.one_mul]
  have hR : (((T⁻¹ : GL ι F)) : Matrix ι ι F) * (ε * (T : Matrix ι ι F)) *
      (((T⁻¹ : GL ι F)) : Matrix ι ι F) =
      (((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε := by
    calc (((T⁻¹ : GL ι F)) : Matrix ι ι F) * (ε * (T : Matrix ι ι F)) *
          (((T⁻¹ : GL ι F)) : Matrix ι ι F)
        = ((((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε) *
            ((T : Matrix ι ι F) * (((T⁻¹ : GL ι F)) : Matrix ι ι F)) := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε) * 1 := by rw [hTT]
      _ = (((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε := by rw [Matrix.mul_one]
  have h := congrArg (fun A : Matrix ι ι F =>
    (((T⁻¹ : GL ι F)) : Matrix ι ι F) * A * (((T⁻¹ : GL ι F)) : Matrix ι ι F)) hT
  rw [hL, hR] at h
  exact h.symm

theorem det_eq_one_of_le_ker {K : Type} [Field K] {H : Subgroup (GL (Fin 3) K)}
    (hH : H ≤ (Matrix.GeneralLinearGroup.det : GL (Fin 3) K →* Kˣ).ker) :
    ∀ g ∈ H, (g : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  intro g hg
  have h2 := congrArg Units.val (MonoidHom.mem_ker.1 (hH hg))
  rwa [Matrix.GeneralLinearGroup.val_det_apply] at h2

open Matrix in
theorem det_scalar_n {F : Type*} [Field F] {n : ℕ} (c : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) F) = c ^ n :=
  Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Units.val_pow_eq_pow_val])

theorem exists_gl_of_mul_eq_one {n : Type} [Fintype n] [DecidableEq n] {F : Type}
    [Field F] (A B : Matrix n n F) (h : A * B = 1) :
    ∃ z : GL n F, (z : Matrix n n F) = A :=
  ⟨⟨A, B, h, mul_eq_one_comm.1 h⟩, rfl⟩

lemma fepome_blockLinearEquiv_gl (K : Type) [Field K]
    (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nonempty ((W ≃ₗ[K] W) ≃* Matrix.GeneralLinearGroup (Fin (Module.finrank K W)) K) := by
  exact ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv K W).symm.trans
    ((Matrix.GeneralLinearGroup.toLin' (Module.finBasis K W)).symm)⟩

lemma fepome_isMulCommutative_gl_of_le_one {K : Type} [Field K] {m' : ℕ}
    (hm' : m' ≤ 1) : IsMulCommutative (Matrix.GeneralLinearGroup (Fin m') K) := by
  rcases (by omega : m' = 0 ∨ m' = 1) with rfl | rfl
  · have : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) K) := inferInstance
    exact isMulCommutative_iff.mpr (fun a b => Subsingleton.elim (a * b) (b * a))
  · exact isMulCommutative_iff.mpr (fun a b => by
      apply Units.ext
      ext i j
      fin_cases i; fin_cases j;
        simp [Matrix.mul_apply, mul_comm])

lemma gDP_inv_mem_adjoin {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]
    {S : Set (GL ι F)} (s : GL ι F) (hs : s ∈ S) :
    ((s⁻¹ : GL ι F) : Matrix ι ι F) ∈ Algebra.adjoin F (Units.val '' S) := by
  have hsA : (s : Matrix ι ι F) ∈ Algebra.adjoin F (Units.val '' S) :=
    Algebra.subset_adjoin ⟨s, hs, rfl⟩
  have hfin : 0 < orderOf s := orderOf_pos s
  have hpow : s ^ (orderOf s - 1) = s⁻¹ := by
    have h1 : s ^ (orderOf s - 1) * s = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hfin, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left h1
  rw [← hpow, Units.val_pow_eq_pow_val]
  exact Subalgebra.pow_mem _ hsA _

lemma gbd_pairwise_commute {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    (Units.val '' S : Set (Matrix ι ι F)).Pairwise Commute := by
  rintro a ⟨s, hs, rfl⟩ b ⟨s', hs', rfl⟩ _
  have h := hS s hs s' hs'
  show (s : Matrix ι ι F) * (s' : Matrix ι ι F) =
    (s' : Matrix ι ι F) * (s : Matrix ι ι F)
  rw [← Units.val_mul, ← Units.val_mul, h]

lemma gbr_adjoin_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S), ∀ b ∈ Algebra.adjoin F (Units.val '' S),
      a * b = b * a := by
  have hcommS : (Units.val '' S : Set (Matrix ι ι F)).Pairwise Commute := by
    rintro a ⟨s, hs, rfl⟩ b ⟨s', hs', rfl⟩ _
    show (s : Matrix ι ι F) * (s' : Matrix ι ι F) = (s' : Matrix ι ι F) * (s : Matrix ι ι F)
    rw [← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (hS s hs s' hs').eq
  have hle : Algebra.adjoin F (Units.val '' S) ≤
      Subalgebra.centralizer F (Subalgebra.centralizer F (Units.val '' S)) :=
    Algebra.adjoin_le_centralizer_centralizer F (Units.val '' S)
  intro a ha b hb
  exact Set.centralizer_centralizer_comm_of_comm hcommS a (hle ha) b (hle hb)

lemma gbr_commute_adjoin {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} {g : Matrix ι ι F}
    (hg : ∀ s ∈ S, g * (s : Matrix ι ι F) = (s : Matrix ι ι F) * g) :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S), g * a = a * g := by
  intro a ha
  refine Algebra.adjoin_induction (p := fun x _ => g * x = x * g) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨s, hs, rfl⟩
    exact hg s hs
  · intro r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

lemma ggJS3_eq_of_blk {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (hj : Function.Injective j)
    {G : Matrix ι ι F → Subgroup U} {ε : Matrix ι ι F} {x y : G ε}
    (hfixx : (j x : Matrix ι ι F) * (1 - ε) = 1 - ε)
    (hfixy : (j y : Matrix ι ι F) * (1 - ε) = 1 - ε)
    (h : (j x : Matrix ι ι F) * ε = (j y : Matrix ι ι F) * ε) :
    x = y := by
  apply Subtype.ext
  apply hj
  apply Units.ext
  calc (j x : Matrix ι ι F)
      = (j x : Matrix ι ι F) * ε + (j x : Matrix ι ι F) * (1 - ε) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = (j x : Matrix ι ι F) * ε + (1 - ε) := by rw [hfixx]
    _ = (j y : Matrix ι ι F) * ε + (1 - ε) := by rw [h]
    _ = (j y : Matrix ι ι F) * ε + (j y : Matrix ι ι F) * (1 - ε) := by rw [hfixy]
    _ = (j y : Matrix ι ι F) := by rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

lemma ggJS3_eq_of_blocks {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (hj : Function.Injective j)
    (P : Finset (Matrix ι ι F)) (hPsum : ∑ p ∈ P, p = 1)
    {x y : U}
    (h : ∀ ε : {p // p ∈ P}, (j x : Matrix ι ι F) * (ε : Matrix ι ι F) =
        (j y : Matrix ι ι F) * (ε : Matrix ι ι F)) :
    x = y := by
  apply hj
  apply Units.ext
  have hsum1 : (∑ ε : {p : Matrix ι ι F // p ∈ P}, (ε : Matrix ι ι F)) = 1 := by
    rw [Finset.sum_coe_sort P (fun i : Matrix ι ι F => i), hPsum]
  calc (j x : Matrix ι ι F)
      = (j x : Matrix ι ι F) * 1 := (Matrix.mul_one _).symm
    _ = (j x : Matrix ι ι F) * (∑ ε : {p : Matrix ι ι F // p ∈ P}, (ε : Matrix ι ι F)) := by
        rw [hsum1]
    _ = ∑ ε : {p : Matrix ι ι F // p ∈ P}, (j x : Matrix ι ι F) * (ε : Matrix ι ι F) := by
        rw [Finset.mul_sum]
    _ = ∑ ε : {p : Matrix ι ι F // p ∈ P}, (j y : Matrix ι ι F) * (ε : Matrix ι ι F) :=
        Finset.sum_congr rfl (fun ε _ => h ε)
    _ = (j y : Matrix ι ι F) * (∑ ε : {p : Matrix ι ι F // p ∈ P}, (ε : Matrix ι ι F)) := by
        rw [Finset.mul_sum]
    _ = (j y : Matrix ι ι F) * 1 := by rw [hsum1]
    _ = (j y : Matrix ι ι F) := Matrix.mul_one _

lemma ggJSo1_exists_prod {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (G : Matrix ι ι F → Subgroup U)
    (P : Finset (Matrix ι ι F))
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (hfix : ∀ p ∈ P, ∀ x ∈ G p, (j x : Matrix ι ι F) * (1 - p) = 1 - p)
    (hcomm : ∀ p ∈ P, ∀ x ∈ G p, (j x : Matrix ι ι F) * p = p * (j x : Matrix ι ι F))
    (g : ∀ ε : {p // p ∈ P}, G (ε : Matrix ι ι F)) :
    ∃ w : U, w ∈ (⨆ ε : {p // p ∈ P}, G (ε : Matrix ι ι F)) ∧
      ∀ ε : {p // p ∈ P},
        (j w : Matrix ι ι F) * (ε : Matrix ι ι F) =
        (j (g ε) : Matrix ι ι F) * (ε : Matrix ι ι F) := by
  classical
  have key : ∀ sT : Finset {p // p ∈ P},
      ∃ w ∈ (⨆ ε ∈ sT, G (ε : Matrix ι ι F)),
        (∀ ε ∈ sT, (j w : Matrix ι ι F) * (ε : Matrix ι ι F) =
          (j (g ε) : Matrix ι ι F) * (ε : Matrix ι ι F)) ∧
        (∀ ε : {p // p ∈ P}, ε ∉ sT →
          (j w : Matrix ι ι F) * (ε : Matrix ι ι F) = (ε : Matrix ι ι F)) := by
    intro sT
    induction sT using Finset.induction_on with
    | empty =>
        refine ⟨1, Subgroup.one_mem _, ?_, ?_⟩
        · intro ε hε; simp at hε
        · intro ε _; show (j 1 : Matrix ι ι F) * (ε : Matrix ι ι F) = (ε : Matrix ι ι F)
          rw [map_one, Units.val_one, Matrix.one_mul]
    | insert a sT ha ih =>
        obtain ⟨w, hw_mem, hw_in, hw_out⟩ := ih
        have hga_fix : (j (g a) : Matrix ι ι F) * (1 - (a : Matrix ι ι F)) =
            1 - (a : Matrix ι ι F) := hfix a a.2 (g a) (g a).2
        have hga_fix_ne : ∀ ε : Matrix ι ι F, ε ∈ P → ε ≠ (a : Matrix ι ι F) →
            (j (g a) : Matrix ι ι F) * ε = ε := by
          intro ε hεP hne
          have h1 : (1 - (a : Matrix ι ι F)) * ε = ε := by
            rw [Matrix.sub_mul, Matrix.one_mul,
              horth a a.2 ε hεP (fun h => hne h.symm), sub_zero]
          calc (j (g a) : Matrix ι ι F) * ε
              = (j (g a) : Matrix ι ι F) * ((1 - (a : Matrix ι ι F)) * ε) := by rw [h1]
            _ = ((j (g a) : Matrix ι ι F) * (1 - (a : Matrix ι ι F))) * ε := by
                rw [Matrix.mul_assoc]
            _ = (1 - (a : Matrix ι ι F)) * ε := by rw [hga_fix]
            _ = ε := h1
        have hle_a : G (a : Matrix ι ι F) ≤ ⨆ p ∈ insert a sT, G (p : Matrix ι ι F) := by
          apply le_iSup_of_le (f := fun p => ⨆ (_ : p ∈ insert a sT), G (p : Matrix ι ι F)) a
          apply le_iSup_of_le (f := fun _ : a ∈ insert a sT =>
            G (a : Matrix ι ι F)) (Finset.mem_insert_self a sT)
          exact le_rfl
        have hle_T : (⨆ p ∈ sT, G (p : Matrix ι ι F)) ≤
            ⨆ p ∈ insert a sT, G (p : Matrix ι ι F) := by
          apply iSup_le; intro p; apply iSup_le; intro hp
          apply le_iSup_of_le (f := fun q =>
            ⨆ (_ : q ∈ insert a sT), G (q : Matrix ι ι F)) p
          apply le_iSup_of_le (f := fun _ : p ∈ insert a sT => G (p : Matrix ι ι F))
            (Finset.mem_insert_of_mem hp)
          exact le_rfl
        refine ⟨(g a) * w, ?_, ?_, ?_⟩
        · exact (⨆ p ∈ insert a sT, G (p : Matrix ι ι F)).mul_mem (hle_a (g a).2) (hle_T hw_mem)
        · intro ε hε
          rw [Finset.mem_insert] at hε
          rcases hε with hεa | hε
          · rw [hεa]
            have hw_a : (j w : Matrix ι ι F) * (a : Matrix ι ι F) = (a : Matrix ι ι F) :=
              hw_out a ha
            rw [map_mul, Units.val_mul, Matrix.mul_assoc, hw_a]
          · have hw_e := hw_in ε hε
            have hcomm_e : (j (g ε) : Matrix ι ι F) * (ε : Matrix ι ι F) =
                (ε : Matrix ι ι F) * (j (g ε) : Matrix ι ι F) := hcomm ε ε.2 (g ε) (g ε).2
            have hga_e : (j (g a) : Matrix ι ι F) * (ε : Matrix ι ι F) = (ε : Matrix ι ι F) :=
              hga_fix_ne (ε : Matrix ι ι F) ε.2 (fun hmat => ha (by
                have hsub : ε = a := Subtype.ext hmat
                exact hsub ▸ hε))
            calc (j ((g a) * w) : Matrix ι ι F) * (ε : Matrix ι ι F)
                = (j (g a) : Matrix ι ι F) *
                    ((j w : Matrix ι ι F) * (ε : Matrix ι ι F)) := by
                  rw [map_mul, Units.val_mul, Matrix.mul_assoc]
              _ = (j (g a) : Matrix ι ι F) *
                    ((j (g ε) : Matrix ι ι F) * (ε : Matrix ι ι F)) := by rw [hw_e]
              _ = (j (g a) : Matrix ι ι F) *
                    ((ε : Matrix ι ι F) * (j (g ε) : Matrix ι ι F)) := by rw [hcomm_e]
              _ = ((j (g a) : Matrix ι ι F) * (ε : Matrix ι ι F)) *
                    (j (g ε) : Matrix ι ι F) := by rw [Matrix.mul_assoc]
              _ = (ε : Matrix ι ι F) * (j (g ε) : Matrix ι ι F) := by rw [hga_e]
              _ = (j (g ε) : Matrix ι ι F) * (ε : Matrix ι ι F) := hcomm_e.symm
        · intro ε hε
          have hne : (ε : Matrix ι ι F) ≠ (a : Matrix ι ι F) := fun hmat =>
            hε ((Subtype.ext hmat).symm ▸ Finset.mem_insert_self a sT)
          have hw_e := hw_out ε (fun hmem => hε (Finset.mem_insert_of_mem hmem))
          rw [map_mul, Units.val_mul, Matrix.mul_assoc, hw_e, hga_fix_ne (ε : Matrix ι ι F) ε.2 hne]
  obtain ⟨w, hw_mem, hw_in, _⟩ := key Finset.univ
  exact ⟨w, by simpa using hw_mem, fun ε => hw_in ε (Finset.mem_univ ε)⟩

lemma ggJSt1_matrix_pow_orderOf {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (b : GL ι K) : (b : Matrix ι ι K) ^ orderOf b = 1 := by
  rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

theorem ggK1Al_det_scalar_units {N : ℕ} {K : Type} [Field K] (c : Kˣ) :
    Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin N) c : GL (Fin N) K) = c ^ N := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Units.val_pow_eq_pow_val]

theorem ggKGOmM_exists_ne_zero_col {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (g : GL ι K) (x : ι) : ∃ y, (g : Matrix ι ι K) y x ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrFun (congrFun g.inv_mul x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp [h] at h1

lemma ggOmW5aB_adjoin_mul_comm {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (b : GL ι K) {a c : Matrix ι ι K}
    (ha : a ∈ Algebra.adjoin K (Units.val '' ({b} : Set (GL ι K))))
    (hc : c ∈ Algebra.adjoin K (Units.val '' ({b} : Set (GL ι K)))) :
    a * c = c * a := by
  have hA : Algebra.adjoin K (Units.val '' ({b} : Set (GL ι K))) =
      Algebra.adjoin K ({(b : Matrix ι ι K)} : Set (Matrix ι ι K)) := by
    rw [Set.image_singleton]
  rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at ha hc
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hc
  rw [← hr, ← hs, ← map_mul, ← map_mul, mul_comm r s]

open scoped MatrixGroups Pointwise in
set_option maxHeartbeats 800000 in
theorem gl_exists_nonzero_entry {F : Type u} [Field F]
    (U : Matrix.GeneralLinearGroup (Fin 2) F) : ∃ i j, U.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : U.val = 0 := Matrix.ext h
  have hdet : Matrix.det U.val ≠ 0 := U.det.ne_zero
  exact hdet (by rw [hzero]; simp)

open scoped Matrix in
theorem gl_inv_mulVec_mulVec {K : Type} [Field K] {n : ℕ} (B : GL (Fin n) K)
    (u : Fin n → K) :
    (((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) *ᵥ
      ((B : Matrix (Fin n) (Fin n) K) *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec]
  have h : ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (B : Matrix (Fin n) (Fin n) K) = 1 := Units.inv_mul B
  rw [h, Matrix.one_mulVec]

lemma gl_mulVec_injective_C01 {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]
    (u : GL n K) : Function.Injective (((u : GL n K) : Matrix n n K).mulVec) :=
  Matrix.mulVec_injective_iff_isUnit.mpr ⟨u, rfl⟩

theorem gl_mulVec_mul' {K : Type} [Field K] {d : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin d) K) (v : Fin d → K) :
    ((A * B : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K).mulVec v
      = (A : Matrix (Fin d) (Fin d) K).mulVec
        ((B : Matrix (Fin d) (Fin d) K).mulVec v) := by
  rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]

open scoped MatrixGroups in
theorem gl_mul_scalar_eq_scalar_mul
    {K : Type u} [Field K]
    (A : GL (Fin 2) K) (c : Kˣ) :
    A * Matrix.GeneralLinearGroup.scalar (Fin 2) c =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * A :=
  (Matrix.GeneralLinearGroup.scalar_commute c A).symm

theorem isDiag_units_inv_val {d : ℕ} {F : Type} [Field F] {a : GL (Fin d) F}
    (ha : (a : Matrix (Fin d) (Fin d) F).IsDiag) :
    (((a⁻¹ : GL (Fin d) F)) : Matrix (Fin d) (Fin d) F).IsDiag := by
  have hAA : (a : Matrix (Fin d) (Fin d) F) *
      (((a⁻¹ : GL (Fin d) F)) : Matrix (Fin d) (Fin d) F) = 1 := by
    simp
  intro i j hij
  have h := congrFun (congrFun hAA i) j
  rw [← ha.diagonal_diag, Matrix.diagonal_mul, Matrix.diag_apply, Matrix.one_apply,
    ite_eq_right hij] at h
  have haii : (a : Matrix (Fin d) (Fin d) F) i i ≠ 0 := by
    intro h0
    have hd := congrFun (congrFun hAA i) i
    rw [← ha.diagonal_diag, Matrix.diagonal_mul, Matrix.diag_apply, Matrix.one_apply_eq,
      h0, zero_mul] at hd
    exact one_ne_zero hd.symm
  exact (mul_eq_zero.mp h).resolve_left haii

theorem k328r1c_exists_gl {F : Type} [Field F] (M : Matrix (Fin 4) (Fin 4) F)
    (h : M.det = 1) : ∃ g : GL (Fin 4) F, (g : Matrix (Fin 4) (Fin 4) F) = M :=
  ⟨((Matrix.isUnit_iff_isUnit_det M).2 (by rw [h]; exact isUnit_one)).unit, IsUnit.unit_spec _⟩

theorem k328r1f_orderOf_diag {F : Type} [Field F] (g : GL (Fin 4) F) (v : Fin 4 → F)
    (hg : (g : Matrix (Fin 4) (Fin 4) F) = Matrix.diagonal v) (h3 : ∀ i, v i ^ 3 = 1)
    (i : Fin 4) (hi : v i ≠ 1) : orderOf g = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime ?_ ?_
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, hg, Matrix.diagonal_pow, Units.val_one]
    have : v ^ 3 = 1 := funext fun j => by simpa using h3 j
    rw [this, Matrix.diagonal_one']
  · intro h1
    apply hi
    have := congrArg (fun m : GL (Fin 4) F => (m : Matrix (Fin 4) (Fin 4) F) i i) h1
    simpa [hg] using this

theorem k328r2f_comm_z {F : Type} [Field F] {ω : F} {z A : GL (Fin 3 ⊕ Fin 3) F}
    (hz : (z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
      Matrix.diagonal (Sum.elim ![ω, ω, ω] ![ω ^ 2, ω ^ 2, ω ^ 2]))
    {X Y : Matrix (Fin 3) (Fin 3) F}
    (hA : (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) = Matrix.fromBlocks X 0 0 Y) :
    A ∈ Subgroup.centralizer {z} := by
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  have hz' : (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
      Matrix.fromBlocks (Matrix.scalar (Fin 3) ω) 0 0 (Matrix.scalar (Fin 3) (ω ^ 2)) := by
    rw [hz, ← Matrix.fromBlocks_diagonal]
    congr 2 <;> (funext i; fin_cases i <;> rfl)
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hz', hA, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [(Matrix.scalar_commute ω (fun r => Commute.all ω r) X).eq,
    (Matrix.scalar_commute (ω ^ 2) (fun r => Commute.all (ω ^ 2) r) Y).eq]

open scoped Matrix commutatorElement in
theorem k328r2f_exists_blk {F : Type} [Field F] {X Y : Matrix (Fin 3) (Fin 3) F}
    (h : Xᵀ * Y = 1) :
    ∃ A : GL (Fin 3 ⊕ Fin 3) F,
      (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) = Matrix.fromBlocks X 0 0 Y := by
  have hY : Y * Xᵀ = 1 := mul_eq_one_comm.mp h
  have hX : X * Yᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hY
  have hYX : Yᵀ * X = 1 := mul_eq_one_comm.mp hX
  refine ⟨⟨Matrix.fromBlocks X 0 0 Y, Matrix.fromBlocks Yᵀ 0 0 Xᵀ, ?_, ?_⟩, rfl⟩
  · simp [Matrix.fromBlocks_multiply, hX, hY]
  · simp [Matrix.fromBlocks_multiply, hYX, h]

open scoped Matrix commutatorElement in
theorem k328r2p_iota_injective {F : Type} [Field F]
    {ι : GL (Fin 3) F →* GL (Fin 3 ⊕ Fin 3) F}
    (hι : ∀ A : GL (Fin 3) F, (ι A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
      Matrix.fromBlocks (A : Matrix (Fin 3) (Fin 3) F) 0 0
        ((A⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ) : Function.Injective ι := by
  intro A B h
  apply Units.ext
  have := congrArg (fun g : GL (Fin 3 ⊕ Fin 3) F =>
    (g : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F)) h
  simp only [hι, Matrix.fromBlocks_inj] at this
  exact this.1

theorem k328r3f_orderOf_three {F : Type} [Field F] {ω : F} (hω1 : ω ≠ 1)
    {g : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) F} (h3 : g ^ 3 = 1)
    (h : (g : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) F) (Sum.inl 0) (Sum.inl 0) =
      ω) :
    orderOf g = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime h3 fun h1 => hω1 ?_
  rw [h1] at h
  simpa using h.symm

open scoped commutatorElement in
open Matrix in
theorem k328r3p_inv_transpose_eq {F : Type} [Field F] (M : GL (Fin 3) F)
    {N : Matrix (Fin 3) (Fin 3) F} (h : (M : Matrix (Fin 3) (Fin 3) F)ᵀ * N = 1) :
    ((M⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ = N := by
  calc ((M⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ
      = ((M⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ *
          ((M : Matrix (Fin 3) (Fin 3) F)ᵀ * N) := by rw [h, Matrix.mul_one]
    _ = (((M : Matrix (Fin 3) (Fin 3) F) * ((M⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))ᵀ) *
          N := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
    _ = N := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]

theorem kgLangCOmMAux_adjoin_comm_reduced {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝕂 : Type} [Field 𝕂] [Finite 𝕂] [CharP 𝕂 2]
    (P : Subgroup (GL ι 𝕂)) (hab : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hodd : Odd (Nat.card P)) :
    (∀ x ∈ Algebra.adjoin 𝕂 ((fun g : GL ι 𝕂 => (g : Matrix ι ι 𝕂)) '' (P : Set _)),
      ∀ y ∈ Algebra.adjoin 𝕂 ((fun g : GL ι 𝕂 => (g : Matrix ι ι 𝕂)) '' (P : Set _)),
        x * y = y * x) ∧
    ∀ x ∈ Algebra.adjoin 𝕂 ((fun g : GL ι 𝕂 => (g : Matrix ι ι 𝕂)) '' (P : Set _)),
      IsNilpotent x → x = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    exact ⟨fun x _ y _ => Subsingleton.elim _ _, fun x _ _ => Subsingleton.elim _ _⟩
  · set s : Set (Matrix ι ι 𝕂) :=
      (fun g : GL ι 𝕂 => (g : Matrix ι ι 𝕂)) '' (P : Set _) with hs
    let S : Subalgebra 𝕂 (Matrix ι ι 𝕂) := Algebra.adjoin 𝕂 s
    have hs_pair : s.Pairwise Commute := by
      intro a ha b hb _
      obtain ⟨g, hg, rfl⟩ := ha
      obtain ⟨h, hh, rfl⟩ := hb
      show Commute (↑g : Matrix ι ι 𝕂) (↑h : Matrix ι ι 𝕂)
      rw [commute_iff_eq, ← Matrix.GeneralLinearGroup.coe_mul, ← Matrix.GeneralLinearGroup.coe_mul,
        hab g hg h hh]
    have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
      have : IsMulCommutative S := Algebra.isMulCommutative_adjoin 𝕂 hs_pair
      intro x hx y hy
      have hcommS : ∀ a b : S, a * b = b * a :=
        isMulCommutative_iff.mp (inferInstance : IsMulCommutative S)
      simpa using congrArg Subtype.val (hcommS ⟨x, hx⟩ ⟨y, hy⟩)
    refine ⟨hcomm, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Algebra (ZMod 2) 𝕂 := ZMod.algebra 𝕂 2
    let : Fintype 𝕂 := Fintype.ofFinite 𝕂
    let f := Module.finrank (ZMod 2) 𝕂
    let m := Nat.card P
    let k := f * Nat.totient m
    have hcard : 2 ^ f = Nat.card 𝕂 := FiniteField.pow_finrank_eq_natCard 2 𝕂
    have hm_pos : 0 < m := by
      have : Nonempty P := ⟨⟨1, one_mem P⟩⟩
      change 0 < Nat.card P
      exact Nat.card_pos
    have hf_pos : 0 < f := by
      change 0 < Module.finrank (ZMod 2) 𝕂
      exact Module.finrank_pos
    have hk_pos : 0 < k := by
      change 0 < f * Nat.totient m
      exact Nat.mul_pos hf_pos (Nat.totient_pos.mpr hm_pos)
    have hcop : Nat.Coprime 2 m := hodd.coprime_two_left
    have hk_mod : 2 ^ k ≡ 1 [MOD m] := by
      have h1 : (2 ^ Nat.totient m) ^ f ≡ 1 ^ f [MOD m] :=
        (Nat.ModEq.pow_totient hcop).pow f
      rw [one_pow] at h1
      have h2 : (2 ^ Nat.totient m) ^ f = 2 ^ k := by
        change (2 ^ Nat.totient m) ^ f = 2 ^ (f * Nat.totient m)
        rw [Nat.mul_comm, pow_mul]
      rwa [← h2]
    have hfixK : ∀ c : 𝕂, c ^ (2 ^ k) = c := by
      intro c
      have hq : 2 ^ k = (Nat.card 𝕂) ^ Nat.totient m := by
        change 2 ^ (f * Nat.totient m) = (Nat.card 𝕂) ^ Nat.totient m
        rw [← hcard, pow_mul]
      rw [hq, ← Fintype.card_eq_nat_card]
      exact FiniteField.pow_card_pow (Nat.totient m) c
    have hfixS : ∀ x ∈ S, x ^ (2 ^ k) = x := by
      intro x hxS
      refine Algebra.adjoin_induction (p := fun x _ => x ^ (2 ^ k) = x) ?_ ?_ ?_ ?_ hxS
      · intro y hy
        obtain ⟨g, hg, rfl⟩ := hy
        have hgm : (↑g : Matrix ι ι 𝕂) ^ m = 1 := by
          have h : g ^ m = 1 := by
            have h' := congrArg Subtype.val (pow_card_eq_one' (G := P) (x := ⟨g, hg⟩))
            simp only [Subgroup.coe_pow] at h'
            simpa [m] using h'
          have h2 := congrArg (fun u : GL ι 𝕂 => (u : Matrix ι ι 𝕂)) h
          simpa using h2
        have h := pow_eq_pow_of_modEq (x := (↑g : Matrix ι ι 𝕂)) hk_mod hgm
        rwa [pow_one] at h
      · intro r
        have hr : algebraMap 𝕂 (Matrix ι ι 𝕂) r = Matrix.scalar ι r := by
          simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
        rw [hr, ← map_pow, hfixK r]
      · intro a b ha hb ha' hb'
        rw [add_pow_char_pow_of_commute (p := 2) (n := k) (hcomm a ha b hb), ha', hb']
      · intro a b ha hb ha' hb'
        rw [Commute.mul_pow (hcomm a ha b hb) (2 ^ k), ha', hb']
    intro x hxS hnil
    obtain ⟨n, hn⟩ := hnil
    have hiter : ∀ t : ℕ, x ^ ((2 ^ k) ^ t) = x := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih]; exact hfixS x hxS
    have h2k_ge_two : 2 ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
    have hle : n ≤ (2 ^ k) ^ n :=
      (le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left h2k_ge_two n)
    have hzero : x ^ ((2 ^ k) ^ n) = 0 := by
      rw [show (2 ^ k) ^ n = n + ((2 ^ k) ^ n - n) from (Nat.add_sub_cancel' hle).symm]
      rw [pow_add, hn, zero_mul]
    rw [hiter n] at hzero
    exact hzero

theorem kgLangS1ALinCoreAux_blockScalar_commute {d : ℕ} {F : Type} [Field F]
    {a : Fin d → ℤ} {w : Fin d → F} {D E : GL (Fin d) F}
    (hD : ∀ i j, a i ≠ a j → (D : Matrix (Fin d) (Fin d) F) i j = 0)
    (hE : (E : Matrix (Fin d) (Fin d) F) = Matrix.diagonal w)
    (hw : ∀ i j, a i = a j → w i = w j) :
    D * E = E * D := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hE]
  ext i j
  have h1 : ((D : Matrix (Fin d) (Fin d) F) * Matrix.diagonal w) i j =
      (D : Matrix (Fin d) (Fin d) F) i j * w j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq]
    · intro k _ hk; rw [Matrix.diagonal_apply_ne _ hk, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (Matrix.diagonal w * (D : Matrix (Fin d) (Fin d) F)) i j =
      w i * (D : Matrix (Fin d) (Fin d) F) i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro k _ hk; rw [Matrix.diagonal_apply_ne _ (Ne.symm hk), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2]
  by_cases hij : a i = a j
  · rw [hw i j hij, mul_comm]
  · rw [hD i j hij, zero_mul, mul_zero]

theorem kgLangTorALinCoreAux_toGL_map {d : ℕ} {F F' : Type} [Field F] [Field F']
    (f : F →+* F') (g : Matrix.SpecialLinearGroup (Fin d) F) :
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map f g) : GL (Fin d) F') =
      Matrix.GeneralLinearGroup.map f (Matrix.SpecialLinearGroup.toGL g) := Units.ext rfl

theorem l212in_conj_scalar {n : ℕ} {K : Type} [Field K] (P : GL (Fin n) K) (c : Kˣ) :
    P * Matrix.GeneralLinearGroup.scalar (Fin n) c * P⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  have hc : Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ Subgroup.center (GL (Fin n) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨c, rfl⟩
  rw [Subgroup.mem_center_iff.mp hc P, mul_assoc, mul_inv_cancel, mul_one]

lemma l937z_suu_scalar_units_injective {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K) := by
  intro c d h
  have h' : Matrix.scalar (Fin n) (c : K) = Matrix.scalar (Fin n) (d : K) := by
    have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) h
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using this
  let i : Fin n := ⟨0, hn⟩
  have h2 := congrFun (congrFun h' i) i
  apply Units.ext
  simpa [Matrix.scalar_apply] using h2

lemma o5b_adjoin_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    ∀ {a b : Matrix ι ι F}, a ∈ Algebra.adjoin F (Units.val '' S) →
      b ∈ Algebra.adjoin F (Units.val '' S) → a * b = b * a := by
  have hcommS : (Units.val '' S : Set (Matrix ι ι F)).Pairwise Commute := by
    rintro a ⟨s, hs, rfl⟩ b ⟨s', hs', rfl⟩ _
    show (s : Matrix ι ι F) * (s' : Matrix ι ι F) = (s' : Matrix ι ι F) * (s : Matrix ι ι F)
    rw [← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (hS s hs s' hs').eq
  let : IsMulCommutative (Algebra.adjoin F (Units.val '' S)) :=
    Algebra.isMulCommutative_adjoin F hcommS
  intro a b ha hb
  have h := mul_comm' (⟨a, ha⟩ : Algebra.adjoin F (Units.val '' S))
    (⟨b, hb⟩ : Algebra.adjoin F (Units.val '' S))
  simpa only [Subalgebra.coe_mul] using congrArg Subtype.val h

lemma pslB3bg2_pairwise_commute {n : ℕ} {K : Type} [Field K] (B : GL (Fin n) K) :
    (Units.val '' ({B} : Set (GL (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K)).Pairwise
      Commute := by
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩ _
  rw [Set.mem_singleton_iff] at hs ht
  subst hs
  subst ht
  exact Commute.refl _

lemma psuCDg2_inv_mul_self {n : ℕ} {K : Type} [Field K] (X : GL (Fin n) K) :
    ((X⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (X : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul]
  simp

theorem s16h_card_GL_fin_le_six {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K = 2) {d : ℕ} (hd : d ≤ 2) : Nat.card (GL (Fin d) K) < 60 := by
  rw [Matrix.card_GL_field]
  interval_cases d <;> simp_all

theorem s16t3_card_gl_le_two {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    {k : ℕ} (hk : k ≤ 2) : Nat.card (GL (Fin k) K) = if k = 2 then 6 else 1 := by
  let := Fintype.ofFinite K
  have hq : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [ite_eq_right (by norm_num : ¬ (0 : ℕ) = 2), Matrix.card_GL_field]
    simp
  · rw [ite_eq_right (by norm_num : ¬ (1 : ℕ) = 2), Matrix.card_GL_field, Fin.prod_univ_one]
    norm_num [hq, Fin.val_zero]
  · rw [ite_eq_left rfl, Matrix.card_GL_field, Fin.prod_univ_two]
    norm_num [hq, Fin.val_zero, Fin.val_one]

theorem s16t3_gl_card_two {K : Type} [Field K] [Fintype K] (hK : Fintype.card K = 2) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) = 6 := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two, hK]
  norm_num

lemma scalar_comm_gl {N : ℕ} {K : Type} [Field K] (u : Kˣ) (X : GL (Fin N) K) :
    Matrix.GeneralLinearGroup.scalar (Fin N) u * X =
      X * Matrix.GeneralLinearGroup.scalar (Fin N) u := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
  exact Matrix.scalar_comm (↑u) (fun r => Commute.all (↑u) r) (X : Matrix (Fin N) (Fin N) K)

theorem toGL_bijective (n : ℕ) :
    Function.Bijective (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* GL (Fin n) (ZMod 2)) := by
  constructor
  · intro A B h
    ext i j
    have := congrArg (fun g : GL (Fin n) (ZMod 2) => (g : Matrix (Fin n) (Fin n) (ZMod 2)) i j) h
    simpa using this
  · intro g
    have hdet : (g : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
      have hu : IsUnit (g : Matrix (Fin n) (Fin n) (ZMod 2)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      generalize (g : Matrix (Fin n) (Fin n) (ZMod 2)).det = d at hu
      have h2 : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
      exact h2 _ (isUnit_iff_ne_zero.mp hu)
    exact ⟨⟨g, hdet⟩, Units.ext rfl⟩

lemma uniCubeRank_scalarGL_injective {N : ℕ} {K : Type} [Field K] (hN : 1 ≤ N) :
    Function.Injective
      (fun u : Kˣ => (Matrix.GeneralLinearGroup.scalar (Fin N) u : GL (Fin N) K)) := by
  intro u v h
  have h' : ((Matrix.GeneralLinearGroup.scalar (Fin N) u : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) =
      ((Matrix.GeneralLinearGroup.scalar (Fin N) v : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) := by
    simpa using congrArg (fun Y : GL (Fin N) K => (Y : Matrix (Fin N) (Fin N) K)) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar] at h'
  have h00 := congrFun (congrFun h' ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h00
  exact Units.ext h00

lemma zpow_mul_mono {K : Type} [Field K] {X Y Z : GL (Fin 6) K}
    (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y) (r i j k : ℕ) :
    Z ^ r * (X ^ i * Y ^ j * Z ^ k) = (X ^ i * Y ^ j * Z ^ k) * Z ^ r := by
  have hZX : Commute Z X := hXZ.symm
  have hZY : Commute Z Y := hYZ.symm
  have hZZ : Commute Z Z := Commute.refl Z
  have h := ((hZX.pow_right i).pow_left r).mul_right
    (((hZY.pow_right j).pow_left r).mul_right ((hZZ.pow_right k).pow_left r))
  simpa only [mul_assoc] using h.eq

section

open Matrix
variable {F : Type*} [Field F] {n : ℕ}

theorem exists_invariant_compl_gl [Finite F] {G : Subgroup (GL (Fin n) F)}
    (hG : (Nat.card G : F) ≠ 0) {W : Submodule F (Fin n → F)}
    (hW : ∀ g ∈ G, ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) F).mulVec w ∈ W) :
    ∃ W' : Submodule F (Fin n → F), IsCompl W W' ∧
      ∀ g ∈ G, ∀ w ∈ W', (g : Matrix (Fin n) (Fin n) F).mulVec w ∈ W' := by
  have : NeZero (Nat.card G : F) := ⟨hG⟩
  let ρ : Representation F G (Fin n → F) :=
    { toFun := fun g => Matrix.toLin' ((g.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun a b => LinearMap.ext fun v => by
        simp [Matrix.toLin'_apply', Matrix.mulVecLin_mul] }
  let σ : Subrepresentation ρ := ⟨W, fun g v hv => hW g g.2 v hv⟩
  obtain ⟨σ', hσ'⟩ := exists_isCompl σ
  refine ⟨σ'.toSubmodule, ⟨?_, ?_⟩, fun x hx w hw => σ'.apply_mem_toSubmodule ⟨x, hx⟩ hw⟩
  · rw [disjoint_iff]
    have := congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hσ'.1)
    exact this
  · rw [codisjoint_iff]
    have := congrArg Subrepresentation.toSubmodule (codisjoint_iff.1 hσ'.2)
    exact this

end

section

open Matrix
variable {K : Type} [Field K]

theorem det_scalar5 (κ : Kˣ) :
    Matrix.GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 5) κ) = κ ^ 5 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, det_diagonal]
  simp

theorem diagonal_apply_pow_three_eq_one {n : ℕ} {A : GL (Fin n) K} {δ : Fin n → K} (hA : A ^ 3 = 1)
    (hd : (A : Matrix (Fin n) (Fin n) K) = diagonal δ) (l : Fin n) : δ l ^ 3 = 1 := by
  have e := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K) l l) hA
  simp only [Units.val_pow_eq_pow_val, hd, diagonal_pow, diagonal_apply_eq, Units.val_one,
    one_apply_eq, Pi.pow_apply] at e
  exact e

theorem eq_one_of_mem_center_of_pow_two_pow [CharP K 2] {m k : ℕ} {t : GL (Fin m) K}
    (ht : t ∈ Subgroup.center (GL (Fin m) K)) (hk : t ^ 2 ^ k = 1) : t = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Units.ext (Matrix.ext fun i => i.elim0)
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have h1 : Matrix.scalar (Fin m) (c ^ 2 ^ k) = Matrix.scalar (Fin m) (1 : K) := by
      rw [map_pow, hc, ← Units.val_pow_eq_pow_val, hk, Units.val_one, map_one]
    have h2 : c ^ 2 ^ k = 1 := Matrix.scalar_inj.mp h1
    have h3 : (c - 1) ^ 2 ^ k = 0 := by rw [sub_pow_char_pow, h2, one_pow, sub_self]
    have h4 : c = 1 :=
      sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero k two_ne_zero)).mp h3)
    exact Units.ext (by rw [← hc, h4, map_one, Units.val_one])

theorem gl_mul_comm_of_subsingleton {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (a b : GL ι K) : a * b = b * a := by
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fintype.sum_subsingleton _ i]
  rw [Subsingleton.elim j i]
  exact mul_comm _ _

theorem trace_inv_conj (g y : GL (Fin 3) K) :
    ((g⁻¹ * y * g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).trace =
      (y : Matrix (Fin 3) (Fin 3) K).trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mul]

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem rkC_det_mul {g h : GL (Fin 6) K}
    (hg : (g : Matrix (Fin 6) (Fin 6) K).det = 1) (hh : (h : Matrix (Fin 6) (Fin 6) K).det = 1) :
    ((g * h : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K).det = 1 := by
  rw [Units.val_mul, Matrix.det_mul, hg, hh, one_mul]

end

section

open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem scalar_fin4_injective : Function.Injective
    (GeneralLinearGroup.scalar (Fin 4) : Kˣ →* GL (Fin 4) K) := by
  intro a b hab
  have := congrArg (fun g : GL (Fin 4) K => (g : Matrix (Fin 4) (Fin 4) K) 0 0) hab
  apply Units.ext
  simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using this

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem s16c11_case5_matrix_scalar_comm (u : Kˣ) (X : Matrix (Fin 2) (Fin 2) K) :
    X * (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) K) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) K) * X := by
  ext i j
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

end

section

open Matrix
variable {d : ℕ} {K : Type} [Field K]

theorem det_scalar_GL (s : Kˣ) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin d) s) = s ^ d := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_scalar, scalar_apply,
    det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val]

end

section

open Matrix
variable {n : ℕ} {F : Type} [Field F]

theorem glScalar_mul_commute {A B : GL (Fin n) F} (hAB : A * B = B * A) (a b : Fˣ) :
    (GeneralLinearGroup.scalar (Fin n) a * A) * (GeneralLinearGroup.scalar (Fin n) b * B) =
      (GeneralLinearGroup.scalar (Fin n) b * B) * (GeneralLinearGroup.scalar (Fin n) a * A) := by
  have hc : ∀ (u : Fˣ) (X : GL (Fin n) F), Commute (GeneralLinearGroup.scalar (Fin n) u) X :=
    fun u X => GeneralLinearGroup.scalar_commute u X
  exact ((hc a _).mul_left ((hc b A).symm.mul_right (show Commute A B from hAB))).eq

end

section

open Subgroup
variable {K : Type} [Field K] [Finite K]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

end

section

open scoped MatrixGroups
open Matrix
variable {Ω : Type} [Field Ω] {n : ℕ}

end

section

open scoped commutatorElement
open Matrix Matrix
variable {K0 : Type} [Field K0]

theorem scalar_mulVec_six (c : K0ˣ) (v : Fin 6 → K0) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 6) c : GL (Fin 6) K0) :
      Matrix (Fin 6) (Fin 6) K0) *ᵥ v = (c : K0) • v := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  funext i
  rw [Matrix.mulVec_diagonal]
  rfl

end

section

open scoped commutatorElement
variable {K : Type} [Field K] {d : ℕ}

theorem val_scalar_gl (c : Kˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin d) c : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      (c : K) • (1 : Matrix (Fin d) (Fin d) K) := by
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]

end

section

variable {F : Type} [Field F] [Finite F] {S : Subgroup (GL (Fin 3) F)}

omit [Finite F] in
theorem coe_sq_one_L3core {x : ↥S} (hx : x * x = 1) :
    (x : GL (Fin 3) F) * x = 1 := by
  have := congrArg Subtype.val hx
  simpa using this

end

section

variable {F : Type} [Field F] [Finite F] {S : Subgroup (GL (Fin 3) F)} {G : Type*} [Group G] {ψ : ↥S →* G}

omit [Finite F] in
theorem coe_ne_one_of_orderOf_L3core {x : ↥S} (hx : orderOf (ψ x) = 2) :
    (x : GL (Fin 3) F) ≠ 1 := by
  intro h
  have h1 : x = 1 := Subtype.ext h
  rw [h1, map_one, orderOf_one] at hx
  norm_num at hx

end

end

end CFSG

end

namespace CFSG.GH74.GLS.Stage2.OddAut
open Matrix
variable {K : Type*} [Field K]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.twPlane_scalar_injective : Function.Injective (GeneralLinearGroup.scalar (Fin 3) : Kˣ →* GL (Fin 3) K) := by
  intro u v h
  have h1 := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 0 0) h
  simp only [coe_scalar_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact Units.ext h1

end CFSG.GH74.GLS.Stage2.OddAut

namespace CFSG.StandardType.ClassicalPosition.Block

public lemma cc_adjoin_comm {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (S : Set (GL ι F)) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    ∀ a ∈ Algebra.adjoin F (Units.val '' S), ∀ b ∈ Algebra.adjoin F (Units.val '' S),
      a * b = b * a := by
  intro a ha b hb
  exact Algebra.adjoin_induction₂ (R := F) (A := Matrix ι ι F) (s := Units.val '' S)
    (p := fun a b _ _ => a * b = b * a)
    (fun x y hx hy => cc_hpair S hS x hx y hy)
    (fun r₁ r₂ => by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    (fun r x hx => by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    (fun r x hx => by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    (fun x y z hx hy hz hxz hyz => by rw [add_mul, mul_add, hxz, hyz])
    (fun x y z hx hy hz hxy hxz => by rw [mul_add, add_mul, hxy, hxz])
    (fun x y z hx hy hz hxz hyz => by
      rw [mul_assoc, hyz, ← mul_assoc, hxz, mul_assoc])
    (fun x y z hx hy hz hxy hxz => by
      rw [← mul_assoc, hxy, mul_assoc, hxz, ← mul_assoc]) (x := a) (y := b) ha hb

end CFSG.StandardType.ClassicalPosition.Block

namespace CFSG.StandardType.ClassicalBlocks

public lemma ggJSo1_card_eq_prod {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (hj : Function.Injective j) (G : Matrix ι ι F → Subgroup U)
    (P : Finset (Matrix ι ι F)) (hPsum : ∑ p ∈ P, p = 1)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (hfix : ∀ p ∈ P, ∀ x ∈ G p, (j x : Matrix ι ι F) * (1 - p) = 1 - p)
    (hcomm : ∀ p ∈ P, ∀ x ∈ G p, (j x : Matrix ι ι F) * p = p * (j x : Matrix ι ι F))
    (C : Subgroup U) (hGleC : ∀ p, G p ≤ C)
    (toBlock : ↥C → ∀ ε : {p // p ∈ P}, G (ε : Matrix ι ι F))
    (htoBlock : ∀ u : ↥C, ∀ ε : {p // p ∈ P},
      (j (toBlock u ε) : Matrix ι ι F) * (ε : Matrix ι ι F) =
      (j (u : U) : Matrix ι ι F) * (ε : Matrix ι ι F)) :
    Nat.card ↥C = ∏ p ∈ P, Nat.card ↥(G p) := by
  classical
  let Ψ : (∀ ε : {p // p ∈ P}, G (ε : Matrix ι ι F)) → ↥C := fun g =>
    ⟨Classical.choose (ggJSo1_exists_prod j G P horth hfix hcomm g),
      (iSup_le (fun ε : {p // p ∈ P} => hGleC (ε : Matrix ι ι F)))
        (Classical.choose_spec (ggJSo1_exists_prod j G P horth hfix hcomm g)).1⟩
  have hsurj : Function.Surjective Ψ := by
    intro u
    refine ⟨toBlock u, ?_⟩
    apply Subtype.ext
    apply ggJS3_eq_of_blocks j hj P hPsum
    intro ε
    rw [(Classical.choose_spec
      (ggJSo1_exists_prod j G P horth hfix hcomm (toBlock u))).2 ε]
    exact htoBlock u ε
  have hinj : Function.Injective Ψ := by
    intro g h hgh
    funext ε
    apply ggJS3_eq_of_blk j hj
      (hfix (ε : Matrix ι ι F) ε.2 (g ε) (g ε).2)
      (hfix (ε : Matrix ι ι F) ε.2 (h ε) (h ε).2)
    have hb : (j ((Ψ g : ↥C) : U) : Matrix ι ι F) * (ε : Matrix ι ι F) =
        (j ((Ψ h : ↥C) : U) : Matrix ι ι F) * (ε : Matrix ι ι F) := by rw [hgh]
    rw [(Classical.choose_spec (ggJSo1_exists_prod j G P horth hfix hcomm g)).2 ε,
      (Classical.choose_spec (ggJSo1_exists_prod j G P horth hfix hcomm h)).2 ε] at hb
    exact hb
  calc Nat.card ↥C = Nat.card (∀ ε : {p // p ∈ P}, G (ε : Matrix ι ι F)) :=
        (Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)).symm
    _ = ∏ ε : {p // p ∈ P}, Nat.card ↥(G (ε : Matrix ι ι F)) := Nat.card_pi
    _ = ∏ p ∈ P, Nat.card ↥(G p) :=
        Finset.prod_coe_sort P (fun p : Matrix ι ι F => Nat.card ↥(G p))

end CFSG.StandardType.ClassicalBlocks

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16k_card_GL_le_six {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Fintype K] (hK : Fintype.card K = 2) (hι : Fintype.card ι ≤ 2) :
    Nat.card (GL ι K) < 60 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := Nat.card_congr (Units.mapEquiv (Matrix.reindexRingEquiv K e).toMulEquiv).toEquiv
  rw [h]
  exact s16h_card_GL_fin_le_six hK hι

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open scoped Matrix commutatorElement

public theorem k328r2p_exists_iota (F : Type) [Field F] :
    ∃ ι : GL (Fin 3) F →* GL (Fin 3 ⊕ Fin 3) F, ∀ A : GL (Fin 3) F,
      (ι A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
        Matrix.fromBlocks (A : Matrix (Fin 3) (Fin 3) F) 0 0
          ((A⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ := by
  have key : ∀ A : GL (Fin 3) F, ∃ B : GL (Fin 3 ⊕ Fin 3) F,
      (B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) =
        Matrix.fromBlocks (A : Matrix (Fin 3) (Fin 3) F) 0 0
          ((A⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)ᵀ := fun A =>
    k328r2f_exists_blk (by rw [← Matrix.transpose_mul]; simp)
  choose f hf using key
  refine ⟨MonoidHom.mk' f fun A B => ?_, hf⟩
  apply Units.ext
  rw [Units.val_mul, hf, hf, hf]
  simp [Matrix.fromBlocks_multiply, mul_inv_rev, Matrix.transpose_mul]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.StandardType.ClassicalPosition.Block

public lemma cc_adjoin_commute_S {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (S : Set (GL ι F)) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (a : Matrix ι ι F) (ha : a ∈ Algebra.adjoin F (Units.val '' S))
    (s : GL ι F) (hs : s ∈ S) :
    a * (s : Matrix ι ι F) = (s : Matrix ι ι F) * a :=
  cc_adjoin_comm S hS a ha (s : Matrix ι ι F)
    (Algebra.subset_adjoin ⟨s, hs, rfl⟩)

end CFSG.StandardType.ClassicalPosition.Block
