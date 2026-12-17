module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.AC
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.Finite.Basic`

Lemmas about notions from `Mathlib.FieldTheory.Finite.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_GL_eight_two :
    Nat.card (GL (Fin 8) (ZMod 2)) = 2 ^ 28 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 17 * 31 * 127 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_eight]
  norm_num

theorem card_GL_four_two : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
  rw [Matrix.card_GL_field 4, ZMod.card, Fin.prod_univ_four]
  norm_num

theorem card_GL_three_two : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

theorem card_SL_zmod_two (n : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) = Nat.card (GL (Fin n) (ZMod 2)) := by
  refine Nat.card_eq_of_bijective (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* GL (Fin n) (ZMod 2))
    ⟨Matrix.SpecialLinearGroup.toGL_injective, fun A => ?_⟩
  have hdet : (A : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
    have h2 := congrArg (fun u : (ZMod 2)ˣ => (u : ZMod 2)) h1
    simpa using h2
  refine ⟨⟨(A : Matrix (Fin n) (Fin n) (ZMod 2)), hdet⟩, ?_⟩
  apply Units.ext
  rfl

theorem card_gl_of_finrank_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (h : Module.finrank (ZMod 2) W = 2) :
    Nat.card (LinearMap.GeneralLinearGroup (ZMod 2) W) = 6 := by
  let e : W ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h, Module.finrank_fin_fun])
  rw [Nat.card_congr (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toEquiv,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := ZMod 2)).toEquiv,
    Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

open Module in
theorem card_linearEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {n : ℕ} (hn : finrank (ZMod 2) V = n) :
    Nat.card (V ≃ₗ[ZMod 2] V) = Nat.card (GL (Fin n) (ZMod 2)) := by
  have e : V ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofFinrankEq V (Fin n → ZMod 2) (by rw [hn, finrank_fin_fun])
  rw [← Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).toEquiv,
    Nat.card_congr (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toEquiv,
    Nat.card_congr (Matrix.GeneralLinearGroup.toLin).toEquiv]

open scoped IsMulCommutative in
open Module in
theorem finrank_range_conj {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (e : W ≃ₗ[ZMod 2] W) (f : W →ₗ[ZMod 2] W) :
    finrank (ZMod 2) (LinearMap.range ((e : W →ₗ[ZMod 2] W) ∘ₗ f ∘ₗ (e.symm : W →ₗ[ZMod 2] W))) =
      finrank (ZMod 2) (LinearMap.range f) := by
  rw [LinearMap.range_comp, LinearEquiv.range_comp]
  exact LinearEquiv.finrank_map_eq e _

theorem finrank_sp (n : ℕ) : Module.finrank (ZMod 2) (Fin n ⊕ Fin n → ZMod 2) = 2 * n := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  ring

open Module in
theorem finrank_vec : finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp

theorem m3_add_self : ∀ X : Matrix (Fin 3) (Fin 3) (ZMod 2), X + X = 0 := by
  decide +kernel

open Matrix in
theorem mulVec_conj (P g : GL (Fin 3) (ZMod 2)) (v : Fin 3 → ZMod 2) :
    ((P * g * P⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ
        ((P : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) =
      (P : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ
        ((g : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

theorem natCard_GL_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  rfl

open Module in
theorem natCard_submodule_eq {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (W : Submodule (ZMod 2) V) : Nat.card W = 2 ^ finrank (ZMod 2) W := by
  have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W)]
  rfl

theorem not_five_dvd_card_GL_three {d : ℕ} (hd : d ≤ 3) :
    ¬ 5 ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)) := by
  rw [Matrix.card_GL_field]
  interval_cases d <;> decide

open Equiv in
theorem sign_mulLeft₀_of_orderOf {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g : ZMod p}
    (hg : orderOf g = p - 1) (hg0 : g ≠ 0) : Perm.sign (Equiv.mulLeft₀ g hg0) = -1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hg1 : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  set f := Equiv.mulLeft₀ g hg0 with hf
  have hfapp : ∀ y, f y = g * y := fun y => rfl
  have hsupp : f.supportFinset = Finset.univ.erase 0 := by
    ext y
    rw [Perm.mem_supportFinset_iff, hfapp]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hy h0
      apply hy
      rw [h0, mul_zero]
    · intro hy h
      have : (g - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact hg1 (sub_eq_zero.mp h')
      · exact hy h'
  have hpow : ∀ n : ℕ, (f ^ n) 1 = g ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hfapp, pow_succ']
  have hcyc : f.IsCycle := by
    refine ⟨1, ?_, fun y hy => ?_⟩
    · rw [hfapp, mul_one]
      exact hg1
    · have hy0 : y ≠ 0 := by
        intro h0
        apply hy
        rw [hfapp, h0, mul_zero]
      let u : (ZMod p)ˣ := Units.mk0 g hg0
      have hu : orderOf u = p - 1 := by rw [← hg, ← orderOf_units]; rfl
      have hcard : Nat.card (Subgroup.zpowers u) = Nat.card (ZMod p)ˣ := by
        rw [Nat.card_zpowers, hu, Nat.card_eq_fintype_card, ZMod.card_units]
      have htop : Subgroup.zpowers u = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
      have hmem : Units.mk0 y hy0 ∈ Subgroup.zpowers u := by rw [htop]; exact Subgroup.mem_top _
      rw [← mem_powers_iff_mem_zpowers] at hmem
      obtain ⟨n, hn⟩ := hmem
      refine ⟨n, ?_⟩
      rw [zpow_natCast, hpow]
      have := congrArg Units.val hn
      simpa [u] using this
  rw [hcyc.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card]
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨k, hk⟩ := hodd
  have : p - 1 = 2 * k := by omega
  rw [this, pow_mul]
  simp

section

open Matrix
variable {n : ℕ}

theorem vec_ext_dot {u w : Fin n → ZMod 2} (h : ∀ x, u ⬝ᵥ x = w ⬝ᵥ x) : u = w := by
  ext i
  have := h (Pi.single i 1)
  simpa using this

end

section

open Matrix
variable {r : ℕ}

theorem det_eq_one_of_zmod_two (A : GL (Fin r) (ZMod 2)) :
    (A : Matrix (Fin r) (Fin r) (ZMod 2)).det = 1 := by
  have hu : IsUnit (A : Matrix (Fin r) (Fin r) (ZMod 2)).det := Matrix.isUnits_det_units A
  generalize (A : Matrix (Fin r) (Fin r) (ZMod 2)).det = d at hu
  fin_cases d
  · exact absurd hu not_isUnit_zero
  · rfl

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem exists_not_mem_span_two (hV : finrank (ZMod 2) V = 3) (w v : V) :
    ∃ u : V, u ∉ Submodule.span (ZMod 2) {w, v} := by
  classical
  by_contra h
  push Not at h
  have htop : Submodule.span (ZMod 2) {w, v} = ⊤ := eq_top_iff.2 fun u _ => h u
  have hle := finrank_span_finset_le_card (R := ZMod 2) ({w, v} : Finset V)
  unfold Set.finrank at hle
  rw [Finset.coe_pair, htop, finrank_top, hV] at hle
  have := Finset.card_le_two (a := w) (b := v)
  omega

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem eq_of_finrank_eq_one {W : Submodule (ZMod 2) V} (hW : finrank (ZMod 2) W = 1)
    {a b : V} (ha : a ∈ W) (hb : b ∈ W) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : a = b := by
  have hb' : (⟨b, hb⟩ : W) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨b, hb⟩ : W) hb').mp hW ⟨a, ha⟩
  have hc' : c • b = a := congrArg Subtype.val hc
  have hc1 : c = 1 := by
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 c with rfl | rfl
    · rw [zero_smul] at hc'; exact absurd hc'.symm ha0
    · rfl
  rw [← hc', hc1, one_smul]

theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[ZMod 2] V) (U : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (U.map f) + finrank (ZMod 2) ↥(U ⊓ LinearMap.ker f) =
      finrank (ZMod 2) U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  rw [← h1, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem natCard_submodule (W : Submodule (ZMod 2) V) :
    Nat.card W = 2 ^ finrank (ZMod 2) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end

section

open scoped MatrixGroups
open Matrix
variable {n : ℕ}

theorem det_eq_one_of_mul_self {s : Matrix (Fin n) (Fin n) (ZMod 2)} (hs : s * s = 1) :
    s.det = 1 := by
  have h := congrArg Matrix.det hs
  rw [Matrix.det_mul, Matrix.det_one] at h
  revert h
  generalize s.det = d
  revert d
  decide

end

section

open scoped commutatorElement
open Matrix
variable {r : ℕ}

theorem mat_add_self (X : Matrix (Fin r) (Fin r) (ZMod 2)) : X + X = 0 := by
  ext a b
  exact CharTwo.add_self_eq_zero _

end

section

variable {K : Type} [Field K]

theorem finrank_zmod_two_eq_two [Algebra (ZMod 2) K] [Finite K] (hK : Nat.card K = 4) :
    Module.finrank (ZMod 2) K = 2 := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [Nat.card_zmod, hK] at h
  have h' : (2 : ℕ) ^ Module.finrank (ZMod 2) K = 2 ^ 2 := by
    rw [← h]
    norm_num
  exact Nat.pow_right_injective (le_refl 2) h'

end

section

theorem GL2_zmod2_centralizer_mem_zpowers (y M : GL (Fin 2) (ZMod 2)) (hy3 : y ^ 3 = 1)
    (hy1 : y ≠ 1) (hM : M * y = y * M) : M ∈ Subgroup.zpowers y := by
  have h : ∀ y : GL (Fin 2) (ZMod 2), y ^ 3 = 1 → y ≠ 1 →
      ∀ M : GL (Fin 2) (ZMod 2), M * y = y * M → M = 1 ∨ M = y ∨ M = y ^ 2 := by decide
  rcases h y hy3 hy1 M hM with rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
  · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2

open scoped Matrix in
open Matrix in
theorem GL_inv_mulVec (A : GL (Fin 4) (ZMod 2)) (v : Fin 4 → ZMod 2) :
    ((A⁻¹ : GL (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ
      ((A : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

open scoped Matrix in
open Matrix in
theorem GL_mulVec_inv (A : GL (Fin 4) (ZMod 2)) (v : Fin 4 → ZMod 2) :
    (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ
      (((A⁻¹ : GL (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

open scoped Matrix in
theorem GL_mulVec_inv_mulVec {n : ℕ} (B : GL (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
      (((B⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem binary_GL_small_card_dvd {d : ℕ} (hd : d ≤ 4) :
    Nat.card (GL (Fin d) (ZMod 2)) ∣ 20160 := by
  rw [Matrix.card_GL_field, ZMod.card]
  interval_cases d <;> simp [Fin.prod_univ_succ]

theorem binary_GL_two_card_dvd {k : ℕ} (hk : k ≤ 2) :
    Nat.card (GL (Fin k) (ZMod 2)) ∣ 6 := by
  rw [Matrix.card_GL_field, ZMod.card]
  interval_cases k <;> simp [Fin.prod_univ_succ]

theorem burnsideJ27_j28_card_E :
    Fintype.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) //
      A.trace = 0 ∧ (A * A = 0 ∨ A * A * A + A + 1 = 0)} = 46 := by
  decide +kernel

theorem card_GL_six : Nat.card (GL (Fin 6) (ZMod 2)) = 20158709760 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

theorem card_linEquiv_two {N : Type} [AddCommGroup N] [Module (ZMod 2) N] [Finite N]
    (h : Module.finrank (ZMod 2) N = 2) : Nat.card (N ≃ₗ[ZMod 2] N) = 6 := by
  classical
  have : Module.Finite (ZMod 2) N := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) N h
  let e : (N ≃ₗ[ZMod 2] N) ≃* GL (Fin 2) (ZMod 2) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) N).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
  rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]
  decide

theorem card_sl3 :
    Fintype.card {X : Matrix (Fin 3) (Fin 3) (ZMod 2) // X.trace = 0} = 256 := by
  decide +kernel

lemma center_GL_three_zmod_two_eq_bot : Subgroup.center (GL (Fin 3) (ZMod 2)) = ⊥ := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, eq_bot_iff]
  rintro _ ⟨r, rfl⟩
  rw [Subsingleton.elim r 1, map_one]
  exact Subgroup.one_mem _

open Matrix Matrix in
theorem certificate8953 {i j : Fin 3} (hij : i ≠ j) :
    (adjugate (Matrix.transvection i j (1 : ZMod 2)))ᵀ = Matrix.transvection j i 1 := by
  rw [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide +kernel

theorem det_ne_of_mul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) (ZMod 2)} (h : X * Y = 1) :
    X.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem det_one_of_mul {A B : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : A * B = 1) : A.det = 1 := by
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h2
  have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
  exact key _ _ h2

open Module in
theorem eq_of_mem_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {U : Submodule (ZMod 2) V} (hU : finrank (ZMod 2) U ≤ 1)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : a = b := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hU
  obtain ⟨c₁, h₁⟩ := hv ⟨a, ha⟩
  obtain ⟨c₂, h₂⟩ := hv ⟨b, hb⟩
  have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases key c₁ with rfl | rfl
  · exact absurd (by simpa using (congrArg Subtype.val h₁).symm) ha0
  rcases key c₂ with rfl | rfl
  · exact absurd (by simpa using (congrArg Subtype.val h₂).symm) hb0
  simpa using (congrArg Subtype.val h₁).symm.trans (congrArg Subtype.val h₂)

open Matrix in
theorem eq_one_of_mulVec_eq {d : ℕ} {g : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h : ∀ x, g *ᵥ x = x) : g = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

open scoped commutatorElement in
open Module in
lemma exists_basis_pair {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (hfin : Module.finrank (ZMod 2) A = 3) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : ∃ B : Basis (Fin 3) (ZMod 2) A, B 0 = a ∧ B 1 = b := by
  have hli2 : LinearIndependent (ZMod 2) ![a, b] := by
    rw [LinearIndependent.pair_iff' ha]
    intro c
    have hc : c = 0 ∨ c = 1 := by
      have h : c.val = 0 ∨ c.val = 1 := by have := c.val_lt; omega
      rcases h with h | h
      · left; exact (ZMod.val_eq_zero c).mp h
      · right
        rw [← ZMod.natCast_zmod_val c, h]
        norm_num
    rcases hc with rfl | rfl
    · simpa using (Ne.symm hb)
    · simpa using hab
  have hproper : Submodule.span (ZMod 2) (Set.range ![a, b]) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range ![a, b])) = 2 := by
      rw [finrank_span_eq_card hli2]; simp
    rw [htop] at h1
    have : Module.finrank (ZMod 2) A = 2 := by simpa using h1
    omega
  obtain ⟨c, -, hc⟩ := _root_.exists_mem_notMem_of_lt hproper
  have hli3 : LinearIndependent (ZMod 2) (Fin.snoc ![a, b] c) :=
    LinearIndependent.finSnoc hli2 hc
  have hcard : Fintype.card (Fin 3) = Module.finrank (ZMod 2) A := by simp [hfin]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli3 hcard, ?_, ?_⟩
  · simp
  · simp

set_option maxRecDepth 100000 in
theorem exists_dot (x' : Fin 3 → ZMod 2) (hx' : x' ≠ 0)
    (t : ZMod 2) : ∃ c : Fin 3 → ZMod 2, c ⬝ᵥ x' = t := by
  classical
  decide +revert

theorem exists_flag_dual : ∀ x : Fin 3 → ZMod 2, x ≠ 0 → ∃ f : Fin 3 → ZMod 2, f ≠ 0 ∧ f ⬝ᵥ x = 0 := by
  decide

open scoped Matrix in
theorem exists_gl_mulVec_eq_linearEquiv {n : ℕ}
    (g : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ B : GL (Fin n) (ZMod 2), ∀ x, (B : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x = g x := by
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv g), fun x => ?_⟩
  have h := Matrix.GeneralLinearGroup.toLin_apply
    (Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv g)) x
  rw [MulEquiv.apply_symm_apply] at h
  simpa using h.symm

theorem exists_mul_ne_mul_GL_three_two : ∃ a b : GL (Fin 3) (ZMod 2), a * b ≠ b * a := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1, 0; 0, 1, 0; 0, 0, 1] (by decide),
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; 1, 1, 0; 0, 0, 1] (by decide), ?_⟩
  intro h
  have := congrArg (fun g : GL (Fin 3) (ZMod 2) => (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0) h
  revert this
  decide

theorem exists_quadratic_refinement
    {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)
    (hB_self : ∀ x : V, B x x = 0) :
    ∃ f : V → W, f 0 = 0 ∧
      ∀ x y : V, f (x + y) = f x + f y + B x y := by
  classical
  let d := Module.finrank (ZMod 2) V
  let basis : Module.Basis (Fin d) (ZMod 2) V :=
    Module.finBasis (ZMod 2) V
  have hadd_self (z : W) : z + z = 0 := by
    nth_rw 2 [← ZModModule.neg_eq_self z]
    exact add_neg_cancel z
  have hB_symm (x y : V) : B x y = B y x := by
    have hsum : B x y + B y x = 0 := by
      have h := hB_self (x + y)
      simp only [map_add, LinearMap.add_apply] at h
      rw [hB_self, hB_self] at h
      simpa only [zero_add, add_zero, add_assoc, add_comm] using h
    calc
      B x y = B x y + (B y x + B y x) := by
        rw [hadd_self, add_zero]
      _ = (B x y + B y x) + B y x := by abel
      _ = B y x := by rw [hsum, zero_add]
  let A : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W :=
    basis.constr (S := ZMod 2) fun i =>
      basis.constr (S := ZMod 2) fun j =>
        if i < j then B (basis i) (basis j) else 0
  have hA_basis (i j : Fin d) :
      A (basis i) (basis j) =
        if i < j then B (basis i) (basis j) else 0 := by
    change
      (basis.constr (S := ZMod 2) fun i =>
        basis.constr (S := ZMod 2) fun j =>
          if i < j then B (basis i) (basis j) else 0)
        (basis i) (basis j) = _
    rw [basis.constr_basis, basis.constr_basis]
  have hA_polar : A + LinearMap.flip A = B := by
    apply basis.ext
    intro i
    apply basis.ext
    intro j
    simp only [LinearMap.add_apply, LinearMap.flip_apply]
    rw [hA_basis, hA_basis]
    by_cases hij : i = j
    · subst j
      simp [hB_self]
    · rcases lt_or_gt_of_ne hij with hij | hji
      · have hnji : ¬j < i := not_lt_of_ge hij.le
        simp [hij, hnji]
      · have hnij : ¬i < j := not_lt_of_ge hji.le
        simp [hji, hnij, hB_symm]
  let f : V → W := fun x => A x x
  refine ⟨f, by simp [f], ?_⟩
  intro x y
  have hp := LinearMap.congr_fun (LinearMap.congr_fun hA_polar x) y
  change A x y + A y x = B x y at hp
  change A (x + y) (x + y) = A x x + A y y + B x y
  calc
    A (x + y) (x + y) =
        A x x + A y x + (A x y + A y y) := by
          simp only [map_add, LinearMap.add_apply]
    _ = A x x + A y y + B x y := by rw [← hp]; abel

open Matrix in
theorem exists_sl_of_linearEquiv {n : ℕ} (φ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ g : SpecialLinearGroup (Fin n) (ZMod 2), ∀ w, (g : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ w =
      φ w := by
  set M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' φ.toLinearMap with hM
  set M' : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' φ.symm.toLinearMap with hM'
  have hMM : M * M' = 1 := by
    rw [hM, hM', ← LinearMap.toMatrix'_comp]
    have : φ.toLinearMap ∘ₗ φ.symm.toLinearMap = LinearMap.id := by ext; simp
    rw [this, LinearMap.toMatrix'_id]
  have hdet : M.det * M'.det = 1 := by rw [← det_mul, hMM, det_one]
  have hd1 : M.det = 1 := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) M.det with h0 | h1
    · rw [h0, zero_mul] at hdet; exact absurd hdet (by decide)
    · exact h1
  refine ⟨⟨M, hd1⟩, fun w => ?_⟩
  show M *ᵥ w = φ w
  rw [hM, LinearMap.toMatrix'_mulVec]
  rfl

open Matrix in
theorem fixed_elem_eq_zero (v : Fin 4 → ZMod 2)
    (h : ∀ i j : Fin 4, i ≠ j → ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) + Matrix.single i j 1) *ᵥ v = v) :
    v = 0 := by
  revert v
  decide

lemma gbd_frobenius_pow_apply {F K : Type} [Field F] [Fintype F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (k : ℕ) (x : K) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k) x =
      x ^ (Fintype.card F ^ k) := by
  rw [AlgEquiv.coe_pow]
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih,
        FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← pow_mul, Nat.mul_comm,
        ← pow_succ]

theorem ggLK_eq_zero_of_det {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {p : ℕ}
    [Fact p.Prime] (hdet : (T.det : ZMod p) ≠ 0) {v : Fin n → ZMod p}
    (hv : ∀ i, ∑ j, (T i j : ZMod p) * v j = 0) : v = 0 := by
  have hmap : ((Int.castRingHom (ZMod p)).mapMatrix T).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact hdet
  refine Matrix.eq_zero_of_mulVec_eq_zero hmap (funext fun i => ?_)
  simpa [Matrix.mulVec, dotProduct] using hv i

lemma ggQ2gc_kernel_eq_zero {p : ℕ} [Fact p.Prime] {Γ : Type} [Fintype Γ]
    [DecidableEq Γ] (N : Matrix Γ Γ (ZMod p)) (hdet : N.det ≠ 0) (κ : Γ → ZMod p)
    (hκ : ∀ i, ∑ j, N i j * κ j = 0) : κ = 0 := by
  have h0 : N.mulVec κ = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    exact hκ i
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet h0

lemma ggQ2xE7a_mulVec_sum (M : Matrix (Fin 7) (Fin 7) (ZMod 3))
    (v : Fin 7 → ZMod 3) (i : Fin 7) :
    M.mulVec v i = ∑ j : Fin 7, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp [Matrix.row]

lemma ggQ2xE8a_mulVec_sum (M : Matrix (Fin 8) (Fin 8) (ZMod 3))
    (v : Fin 8 → ZMod 3) (i : Fin 8) :
    M.mulVec v i = ∑ j : Fin 8, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp [Matrix.row]

theorem gl2_comm_mem (y M : GL (Fin 2) (ZMod 2))
    (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1) (hM : M * y = y * M) :
    M = 1 ∨ M = y ∨ M = y ^ 2 := by
  have h : ∀ y : GL (Fin 2) (ZMod 2), y ^ 3 = 1 → y ≠ 1 →
      ∀ M : GL (Fin 2) (ZMod 2), M * y = y * M →
      M = 1 ∨ M = y ∨ M = y ^ 2 := by decide
  exact h y hy3 hy1 M hM

theorem glOne_eq_one (P : GL (Fin 1) (ZMod 2)) : P = 1 := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi
  subst hj
  have hu : IsUnit ((P : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0) := by
    have h := P.isUnit
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one] at h
  have hne : (P : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 ≠ 0 := isUnit_iff_ne_zero.mp hu
  have h2 : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  rw [h2 _ hne]
  rfl

open scoped Matrix in
lemma gl_mulVec_ne_zero {n : ℕ} (A : GL (Fin n) (ZMod 3))
    {v : Fin n → ZMod 3} (hv : v ≠ 0) :
    ((A : Matrix (Fin n) (Fin n) (ZMod 3)) *ᵥ v) ≠ 0 := by
  intro h
  apply hv
  have h1 : (((A⁻¹ : GL (Fin n) (ZMod 3)) : Matrix (Fin n) (Fin n) (ZMod 3)) *
      (A : Matrix (Fin n) (Fin n) (ZMod 3))) *ᵥ v = v := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have h2 : (((A⁻¹ : GL (Fin n) (ZMod 3)) : Matrix (Fin n) (Fin n) (ZMod 3)) *
      (A : Matrix (Fin n) (Fin n) (ZMod 3))) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [h2] at h1
  exact h1.symm

theorem inv_mul_val (A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) : (A⁻¹).1 * A.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel A)

theorem k328r4c_map_symm {F : Type} [Field F] (e : ZMod 2 ≃+* F) (g : GL (Fin 6) F) :
    Matrix.GeneralLinearGroup.map e.toRingHom
      (Matrix.GeneralLinearGroup.map e.symm.toRingHom g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact e.apply_symm_apply _

theorem k328r5c_map_symm {F : Type} [Field F] (e : ZMod 2 ≃+* F) (g : GL (Fin 7) F) :
    Matrix.GeneralLinearGroup.map e.toRingHom
      (Matrix.GeneralLinearGroup.map e.symm.toRingHom g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact e.apply_symm_apply _

theorem l10b_even_of_sq_eq_neg_one {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    [FiniteDimensional (ZMod 3) M] (g : Module.End (ZMod 3) M) (hg : g * g = -1) :
    Even (Module.finrank (ZMod 3) M) := by
  have hsq : ∀ y : ZMod 3, y * y ≠ -1 := by decide
  have hneg : (-1 : Module.End (ZMod 3) M) = (-1 : ZMod 3) • (1 : Module.End (ZMod 3) M) := by
    simp
  have hdet : LinearMap.det g * LinearMap.det g = (-1) ^ Module.finrank (ZMod 3) M := by
    have h := congrArg LinearMap.det hg
    rw [Module.End.mul_eq_comp, LinearMap.det_comp, hneg, LinearMap.det_smul,
      Module.End.one_eq_id, LinearMap.det_id, mul_one] at h
    exact h
  rcases Nat.even_or_odd (Module.finrank (ZMod 3) M) with he | ho
  · exact he
  · exfalso
    have hodd : (-1 : ZMod 3) ^ Module.finrank (ZMod 3) M = -1 := ho.neg_one_pow
    rw [hodd] at hdet
    exact hsq _ hdet

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
theorem line_decide : ∀ F : Finset (Fin 3 → ZMod 2), (0 : Fin 3 → ZMod 2) ∈ F →
    (∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) → F.card = 4 →
    (∀ v ∈ F, (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec v ∈ F) →
    (∀ v ∈ F, (!![1, 0, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec v ∈ F) →
    F = Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v 2 = 0) := by
  decide +kernel

theorem mat5_add_self (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : M + M = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.zero_apply]
  generalize M i j = a
  revert a; decide

theorem mulVec_gl (g h : GL (Fin 3) (ZMod 2)) (v : Fin 3 → ZMod 2) :
    ((g * h : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec v =
      (g : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec ((h : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec v) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]

open Matrix in
theorem mulVec_inv_mulVec_gl (g : GL (Fin 3) (ZMod 2)) (v : Fin 3 → ZMod 2) :
    ((g⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ
      ((g : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

theorem mul_inv_val (A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) : A.1 * (A⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel A)

theorem natCard_GL_five : Nat.card (GL (Fin 5) (ZMod 2)) = 9999360 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

theorem natCard_GL_four {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (h : Module.finrank (ZMod 2) M = 4) : Nat.card (M ≃ₗ[ZMod 2] M) = 20160 := by
  classical
  have : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) M h
  let e : (M ≃ₗ[ZMod 2] M) ≃* GL (Fin 4) (ZMod 2) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
  rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]
  decide

theorem natCard_eq_two_pow_finrank' (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V), Nat.card_zmod]

open Module in
theorem natCard_linearEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : finrank (ZMod 2) W = 3) : Nat.card (W ≃ₗ[ZMod 2] W) = 168 := by
  have : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  let b : Module.Basis (Fin 3) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hW
  calc
    Nat.card (W ≃ₗ[ZMod 2] W)
        = Nat.card (LinearMap.GeneralLinearGroup (ZMod 2) W) :=
          (Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) W).toEquiv).symm
    _ = Nat.card (GL (Fin 3) (ZMod 2)) :=
          (Nat.card_congr (Matrix.GeneralLinearGroup.toLin' b).toEquiv).symm
    _ = 168 := by
          rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]
          norm_num

theorem pow_five_two : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A ^ 5 = 1 → A = 1 := by
  decide +kernel

theorem s16c1610_card_GL_two (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

lemma sec9e_card
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    {f : E →* Module.End (ZMod 3) V} {n : ℕ} {b : Module.Basis (Fin n) (ZMod 3) V}
    {μ : E → Fin n → ZMod 3} (hb : ∀ g j, f g (b j) = μ g j • b j)
    (hμ : ∀ g j, μ g j = 1 ∨ μ g j = -1) (g : E) :
    (Finset.univ.filter (fun j : Fin n => μ g j = -1)).card =
      Module.finrank (ZMod 3) (LinearMap.range (f g - 1)) := by
  have hsub : ∀ j : Fin n, (f g - 1) (b j) = (μ g j - 1) • b j := by
    intro j
    calc (f g - 1) (b j) = f g (b j) - (1 : Module.End (ZMod 3) V) (b j) := by
          rw [LinearMap.sub_apply]
      _ = μ g j • b j - b j := by rw [one_apply_eq_self, hb]
      _ = μ g j • b j - (1 : ZMod 3) • b j := by rw [one_smul]
      _ = (μ g j - 1) • b j := by rw [sub_smul]
  have hdiag : LinearMap.toMatrix b b (f g - 1) = Matrix.diagonal (fun j => μ g j - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [LinearMap.toMatrix_apply, hsub]
    · simp [LinearMap.toMatrix_apply, hsub, hij]
  have hfilter : Finset.univ.filter (fun j : Fin n => μ g j - 1 ≠ 0) =
      Finset.univ.filter (fun j : Fin n => μ g j = -1) := by
    apply Finset.filter_congr
    intro j _
    rcases hμ g j with h | h <;> rw [h] <;> decide
  have hrank : (LinearMap.toMatrix b b (f g - 1)).rank =
      Module.finrank (ZMod 3) (LinearMap.range (f g - 1)) := by
    rw [Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b (f g - 1)) b b,
      Matrix.toLin_toMatrix]
  have hrank2 : (LinearMap.toMatrix b b (f g - 1)).rank =
      Fintype.card {j : Fin n // μ g j - 1 ≠ 0} := by
    rw [hdiag, Matrix.rank_diagonal]
  have hcard : (Finset.univ.filter (fun j : Fin n => μ g j = -1)).card =
      Fintype.card {j : Fin n // μ g j - 1 ≠ 0} := by
    rw [Fintype.card_subtype, ← hfilter]
  calc (Finset.univ.filter (fun j : Fin n => μ g j = -1)).card
      = Fintype.card {j : Fin n // μ g j - 1 ≠ 0} := hcard
    _ = (LinearMap.toMatrix b b (f g - 1)).rank := hrank2.symm
    _ = Module.finrank (ZMod 3) (LinearMap.range (f g - 1)) := hrank

theorem six_dvd_card_GL (m : ℕ) (h3 : 3 ≤ m) : 6 ∣ Nat.card (GL (Fin m) (ZMod 2)) := by
  rw [Matrix.card_GL_field, ZMod.card]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have h6 : 6 ∣ 2 ^ (k + 3) - 2 ^ (k + 1) := by
    refine ⟨2 ^ k, ?_⟩
    have : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  exact h6.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨k + 1, by omega⟩ : Fin (k + 3))))

open Matrix in
theorem sl2_fixed_of_order_three (M : SpecialLinearGroup (Fin 2) (ZMod 2)) (h3 : M ^ 3 = 1)
    (h1 : M ≠ 1) (x : Fin 2 → ZMod 2) (hx : (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ x = x) :
    x = 0 := by
  revert M h3 h1 x hx
  decide +revert

theorem sp_matrix_add_self (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) : M + M = 0 := by
  ext i j
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  exact h _

theorem sub_one_eq_add_one {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : M - 1 = M + 1 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  generalize M i j = a
  generalize (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j = b
  revert a b
  decide

open scoped Matrix in
theorem t8_congr_congr (M N B : Matrix (Fin 5) (Fin 5) (ZMod 2)) :
    M * (N * B * Nᵀ) * Mᵀ = M * N * B * (M * N)ᵀ := by
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem transvection_mulVec_nsbg {m : ℕ} (i j : Fin m) (w : Fin m → ZMod 2) :
    (Matrix.transvection i j (1 : ZMod 2)).mulVec w = w + Pi.single i (w j) := by
  funext l
  simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, Pi.single_apply,
    Function.update_apply]

theorem w172s_span_range_eq_top {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {ι : Type*} (f : ι → Module.Dual (ZMod 2) E) [FiniteDimensional (ZMod 2) E]
    (hf : ⨅ i, LinearMap.ker (f i) = ⊥) :
    Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  intro K _
  refine FiniteDimensional.mem_span_of_iInf_ker_le_ker ?_
  rw [hf]; exact bot_le

theorem w183_l34Aux2_finrank_range_norm_congr {Q Q' : Type} [AddCommGroup Q]
    [Module (ZMod 2) Q] [AddCommGroup Q'] [Module (ZMod 2) Q'] (L : Q ≃ₗ[ZMod 2] Q')
    {A : Q →ₗ[ZMod 2] Q} {B : Q' →ₗ[ZMod 2] Q'} (h : ∀ x, L (A x) = B (L x)) (n : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.range (∑ i ∈ Finset.range n, A ^ i)) =
      Module.finrank (ZMod 2) (LinearMap.range (∑ i ∈ Finset.range n, B ^ i)) := by
  have key : ∀ x : Q, (L : Q →ₗ[ZMod 2] Q') (A x) = B ((L : Q →ₗ[ZMod 2] Q') x) :=
    fun x => h x
  have hpow : ∀ i : ℕ, ∀ x : Q,
      (L : Q →ₗ[ZMod 2] Q') ((A ^ i) x) = (B ^ i) ((L : Q →ₗ[ZMod 2] Q') x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
        intro x
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih (A x), key x]
  have hcomp : ∀ x : Q, (L : Q →ₗ[ZMod 2] Q') ((∑ i ∈ Finset.range n, A ^ i) x) =
      (∑ i ∈ Finset.range n, B ^ i) ((L : Q →ₗ[ZMod 2] Q') x) := by
    intro x
    rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hpow i x
  have hmap : (LinearMap.range (∑ i ∈ Finset.range n, A ^ i)).map
      (L : Q →ₗ[ZMod 2] Q') = LinearMap.range (∑ i ∈ Finset.range n, B ^ i) := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hx
      rw [hcomp z]
      exact ⟨(L : Q →ₗ[ZMod 2] Q') z, rfl⟩
    · intro y hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨(∑ i ∈ Finset.range n, A ^ i) (L.symm z), ⟨L.symm z, rfl⟩, ?_⟩
      rw [hcomp]
      congr 1
      exact L.apply_symm_apply z
  have h := LinearEquiv.finrank_map_eq L (LinearMap.range (∑ i ∈ Finset.range n, A ^ i))
  rw [hmap] at h
  exact h.symm

set_option maxRecDepth 4000 in
theorem zmod2_pow_six : ∀ φ : Matrix (Fin 2) (Fin 2) (ZMod 2), φ.det ≠ 0 → φ ^ 6 = 1 := by decide

section

open Matrix
variable {n : ℕ}

theorem mulVec_transvection {i j : Fin n} (hij : i ≠ j) (v : Fin n → ZMod 2) :
    ((SpecialLinearGroup.transvection hij (1 : ZMod 2) : SpecialLinearGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v = v + Pi.single i (v j) := by
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext k
  by_cases hk : k = i
  · subst hk
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
  · simp [Matrix.mulVec, dotProduct, Ne.symm hk, hk]

theorem single_dot (i : Fin n) (v : Fin n → ZMod 2) :
    (Pi.single i 1 : Fin n → ZMod 2) ⬝ᵥ v = v i := by
  simp

end

section

open Module
variable {E : Type*} {F : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]

end

section

open Module
variable {Q : Type} [AddCommGroup Q] [Module (ZMod 2) Q] [Finite Q]

theorem natCard_space_four (hdim : finrank (ZMod 2) Q = 4) : Nat.card Q = 16 := by
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Q)
  rw [Nat.card_zmod, hdim] at this
  simpa using this

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem exists_pair_of_two_le [FiniteDimensional (ZMod 2) V] {U : Submodule (ZMod 2) V}
    (hU : 2 ≤ finrank (ZMod 2) U) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2) (M := U) (n := 2) hU
  have hf' : LinearIndependent (ZMod 2) (fun i => (f i : V)) :=
    hf.map' U.subtype (Submodule.ker_subtype U)
  exact ⟨f 0, (f 0).2, f 1, (f 1).2, hf'.ne_zero 0, hf'.ne_zero 1,
    fun h => absurd (hf'.injective h) (by decide)⟩

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

theorem two_le_finrank_of_ne {U : Submodule (ZMod 2) V} {a b : V} (ha : a ∈ U)
    (hb : b ∈ U) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) : 2 ≤ finrank (ZMod 2) U := by
  by_contra h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp (by omega : finrank (ZMod 2) U ≤ 1)
  obtain ⟨c₁, h₁⟩ := hv ⟨a, ha⟩
  obtain ⟨c₂, h₂⟩ := hv ⟨b, hb⟩
  have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases key c₁ with rfl | rfl
  · exact ha0 (by simpa using (congrArg Subtype.val h₁).symm)
  rcases key c₂ with rfl | rfl
  · exact hb0 (by simpa using (congrArg Subtype.val h₂).symm)
  exact hab (by simpa using (congrArg Subtype.val h₁).symm.trans (congrArg Subtype.val h₂))

end

section

open Module
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

theorem fix_of_finrank_one {L : Submodule (ZMod 2) W} (hL : Module.finrank (ZMod 2) L = 1)
    {s : W ≃ₗ[ZMod 2] W} (hs : ∀ w ∈ L, s w ∈ L) : ∀ w ∈ L, s w = w := by
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L) (by
    intro h
    subst h
    simp at hL)
  have hspan : ∀ w ∈ L, ∃ c : ZMod 2, c • v = w := by
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v, hvL⟩ : L)
      (fun h => hv0 (congrArg Subtype.val h))).mp hL ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have key : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  have hsv : s v = v := by
    obtain ⟨d, hd⟩ := hspan (s v) (hs v hvL)
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hd
      exact hv0 (s.map_eq_zero_iff.mp hd.symm)
    rw [key d hd0, one_smul] at hd
    exact hd.symm
  intro w hw
  obtain ⟨c, rfl⟩ := hspan w hw
  rw [map_smul, hsv]

end

section

open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

lemma sec4F_card_le_finrank {ι : Type} [Fintype ι] {v : ι → V}
    (hv : LinearIndependent (ZMod 3) v) {W : Submodule (ZMod 3) V} (hW : ∀ i, v i ∈ W) :
    Fintype.card ι ≤ Module.finrank (ZMod 3) W := by
  have hle : Submodule.span (ZMod 3) (Set.range v) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hW i
  calc Fintype.card ι
      = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range v)) :=
        (finrank_span_eq_card hv).symm
    _ ≤ Module.finrank (ZMod 3) W := Submodule.finrank_mono hle

end

section

open scoped Matrix
variable {n : ℕ}

end

section

open scoped MatrixGroups
open Matrix
variable {n : ℕ}

end

section

open scoped MatrixGroups
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem det_ne_zero_gl2 (A : GL (Fin 2) (ZMod p)) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det (A : Matrix (Fin 2) (Fin 2) (ZMod p))).mp A.isUnit
  exact this.ne_zero

end

section

open scoped commutatorElement
variable {k : ℕ}

theorem single_dot_single_ne {i j : Fin k} (hij : i ≠ j) :
    (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) ⬝ᵥ Pi.single i 1 = 0 := by
  rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hij.symm]

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
theorem finrank_top_eq (d : ℕ)
    (h : Module.finrank (ZMod 2) ↥(⊤ : Submodule (ZMod 2) V) = d) :
    Module.finrank (ZMod 2) V = d := by
  rwa [finrank_top] at h

end

section

variable {W : Type} [CommGroup W]

end

section

variable {n : ℕ}

theorem gl_ext' {A B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (h : ∀ v : Fin n → ZMod 2,
      (A : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v = (B : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v) :
    A = B :=
  Units.ext (Matrix.ext_of_mulVec_single fun _ => h _)

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

theorem toMatrix_mul_three (f : Module.Basis (Fin 4) (ZMod p) U)
    (a b c : U ≃ₗ[ZMod p] U) :
    LinearMap.toMatrix f f ((a * b * c : U ≃ₗ[ZMod p] U) : U →ₗ[ZMod p] U) =
      LinearMap.toMatrix f f (a : U →ₗ[ZMod p] U) *
        LinearMap.toMatrix f f (b : U →ₗ[ZMod p] U) *
        LinearMap.toMatrix f f (c : U →ₗ[ZMod p] U) := by
  rw [show ((a * b * c : U ≃ₗ[ZMod p] U) : U →ₗ[ZMod p] U) =
      (a : U →ₗ[ZMod p] U) * (b : U →ₗ[ZMod p] U) * (c : U →ₗ[ZMod p] U) from rfl]
  simp only [LinearMap.toMatrix_mul]

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U]

lemma finrank_sup_four_sub_three {M0 M1 M2 M3 : Submodule (ZMod p) U}
    (h0 : Module.finrank (ZMod p) ↥M0 = 1) (h1 : Module.finrank (ZMod p) ↥M1 = 1)
    (h2 : Module.finrank (ZMod p) ↥M2 = 1) (h3 : Module.finrank (ZMod p) ↥M3 = 1)
    (htop : Module.finrank (ZMod p) ↥(M0 ⊔ M1 ⊔ M2 ⊔ M3) = 4) :
    Module.finrank (ZMod p) ↥(M0 ⊔ M2 ⊔ M3) = 3 := by
  set S : Submodule (ZMod p) U := M0 ⊔ M2 ⊔ M3 with hS
  have htop' : S ⊔ M1 = M0 ⊔ M1 ⊔ M2 ⊔ M3 := by rw [hS]; ac_rfl
  have h02 : Module.finrank (ZMod p) ↥(M0 ⊔ M2) ≤ 2 := by
    have h := Submodule.finrank_add_le_finrank_add_finrank M0 M2
    omega
  have hSle : Module.finrank (ZMod p) ↥S ≤ 3 := by
    have h := Submodule.finrank_add_le_finrank_add_finrank (M0 ⊔ M2) M3
    rw [hS]
    omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S M1
  rw [htop', htop] at hmod
  have : Module.finrank (ZMod p) ↥(S ⊓ M1) = 0 ∧
      Module.finrank (ZMod p) ↥S + Module.finrank (ZMod p) ↥M1 = 4 := by omega
  omega

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U] {f : Module.Basis (Fin 4) (ZMod p) U}

omit [Module.Finite (ZMod p) U] in
lemma linEq_of_toMatrix_eq_test {g h : U ≃ₗ[ZMod p] U}
    (H : LinearMap.toMatrix f f g.toLinearMap = LinearMap.toMatrix f f h.toLinearMap) : g = h := by
  have hL := (LinearMap.toMatrix f f).injective H
  ext x
  simpa using congrArg (fun L : U →ₗ[ZMod p] U => L x) hL

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract
open scoped Pointwise
open Submodule
open LinearMap
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

public theorem smulRight_mem_span {ι M₁ : Type*} [AddCommGroup M₁] [Module (ZMod 2) M₁]
    (f : ι → Module.Dual (ZMod 2) E) [FiniteDimensional (ZMod 2) E]
    (hf : ⨅ i, LinearMap.ker (f i) = ⊥) (z : M₁) (g : Module.Dual (ZMod 2) E) :
    g.smulRight z ∈ Submodule.span (ZMod 2) (Set.range fun i => (f i).smulRight z) := by
  have hg : g ∈ Submodule.span (ZMod 2) (Set.range f) := by
    rw [w172s_span_range_eq_top f hf]; exact Submodule.mem_top
  let T : Module.Dual (ZMod 2) E →ₗ[ZMod 2] (E →ₗ[ZMod 2] M₁) :=
    { toFun := fun f => f.smulRight z
      map_add' := fun a b => by ext x; simp [add_smul]
      map_smul' := fun c a => by
        ext x
        show (c • a) x • z = c • (a x • z)
        rw [LinearMap.smul_apply, smul_eq_mul, mul_smul] }
  have hmap : T g ∈ Submodule.map T (Submodule.span (ZMod 2) (Set.range f)) :=
    ⟨g, hg, rfl⟩
  rw [Submodule.map_span] at hmap
  have hset : T '' Set.range f = Set.range (fun i => (f i).smulRight z) := by
    ext m; constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩
  rw [hset] at hmap
  exact hmap

end CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract

namespace CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract

public theorem span_smulRight_eq_top {N M₁ : Type*} [AddCommGroup N] [Module (ZMod 2) N]
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [FiniteDimensional (ZMod 2) M₁]
    {ι : Type*} (f : ι → Module.Dual (ZMod 2) N)
    [FiniteDimensional (ZMod 2) N] (hf : ⨅ i, LinearMap.ker (f i) = ⊥) :
    Submodule.span (ZMod 2)
      {g : N →ₗ[ZMod 2] M₁ | ∃ i z, g = (f i).smulRight z} = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  suffices H : ∀ r, ∀ φ : N →ₗ[ZMod 2] M₁,
      Module.finrank (ZMod 2) (LinearMap.range φ) = r →
      φ ∈ Submodule.span (ZMod 2) {g : N →ₗ[ZMod 2] M₁ | ∃ i z, g = (f i).smulRight z} by
    exact H _ φ rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro φ hr
    by_cases hφ : φ = 0
    · rw [hφ]; exact Submodule.zero_mem _
    · have hrange : LinearMap.range φ ≠ ⊥ := by
        intro h
        exact hφ (LinearMap.range_eq_bot.mp h)
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange
      obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hz0
      set ψ : N →ₗ[ZMod 2] M₁ := φ - (lam.comp φ).smulRight z with hψ
      have hψrange : LinearMap.range ψ ≤ LinearMap.range φ ⊓ LinearMap.ker lam := by
        rintro _ ⟨x, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [hψ, LinearMap.sub_apply, LinearMap.smulRight_apply]
          exact Submodule.sub_mem _ ⟨x, rfl⟩ (Submodule.smul_mem _ _ hz)
        · show lam (ψ x) = 0
          rw [hψ, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, map_sub,
            map_smul, hlam, smul_eq_mul, mul_one]
          exact sub_self _
      have hproper : LinearMap.range φ ⊓ LinearMap.ker lam < LinearMap.range φ := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hz_in : z ∈ LinearMap.range φ ⊓ LinearMap.ker lam := by rw [heq]; exact hz
        have hz_ker : z ∈ LinearMap.ker lam := hz_in.2
        rw [LinearMap.mem_ker, hlam] at hz_ker
        exact one_ne_zero hz_ker
      have hfin : Module.finrank (ZMod 2) (LinearMap.range ψ) < r := by
        rw [← hr]
        exact lt_of_le_of_lt (Submodule.finrank_mono hψrange)
          (Submodule.finrank_lt_finrank_of_lt hproper)
      have hψspan : ψ ∈ Submodule.span (ZMod 2)
          {g : N →ₗ[ZMod 2] M₁ | ∃ i z, g = (f i).smulRight z} :=
        ih _ hfin ψ rfl
      have hf₀span : (lam.comp φ).smulRight z ∈ Submodule.span (ZMod 2)
          {g : N →ₗ[ZMod 2] M₁ | ∃ i z, g = (f i).smulRight z} := by
        refine Submodule.span_mono ?_ (smulRight_mem_span (E := N) f hf z (lam.comp φ))
        rintro _ ⟨i, rfl⟩
        exact ⟨i, z, rfl⟩
      have : φ = ψ + (lam.comp φ).smulRight z := by rw [hψ]; abel
      rw [this]
      exact Submodule.add_mem _ hψspan hf₀span

end CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract

namespace CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract

public theorem eq_top_of_smulRight_mem {N M₁ : Type*} [AddCommGroup N] [Module (ZMod 2) N]
    [FiniteDimensional (ZMod 2) N] [AddCommGroup M₁] [Module (ZMod 2) M₁]
    [FiniteDimensional (ZMod 2) M₁] {ι : Type*} (f : ι → Module.Dual (ZMod 2) N)
    (hf : ⨅ i, LinearMap.ker (f i) = ⊥) (Φ : Submodule (ZMod 2) (N →ₗ[ZMod 2] M₁))
    (hΦ : ∀ (i : ι) (z : M₁), (f i).smulRight z ∈ Φ) : Φ = ⊤ := by
  rw [eq_top_iff, ← span_smulRight_eq_top (M₁ := M₁) f hf, Submodule.span_le]
  rintro _ ⟨i, z, rfl⟩
  exact hΦ i z

end CFSG.LocalAnalysis.WeakClosure81.FourteenTwoAbstract
