module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Order.CompletePartialOrder
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.Finite.GaloisField`

Lemmas about notions from `Mathlib.FieldTheory.Finite.GaloisField` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_SL_galoisField (n p e : ℕ) [Fact p.Prime] [NeZero n] (he : e ≠ 0) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) (GaloisField p e)) =
      (∏ i : Fin n, ((p ^ e) ^ n - (p ^ e) ^ (i : ℕ))) / (p ^ e - 1) := by
  have : Fintype (GaloisField p e) := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, GaloisField.card p e he]

theorem card_galoisField_two_mul_one (p : ℕ) [Fact p.Prime] :
    Nat.card (GaloisField p (2 * 1)) = (p ^ 1) ^ 2 := by
  rw [GaloisField.card p (2 * 1) (by norm_num)]
  ring

theorem card_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

theorem galoisField_exists_unit_of_not_dvd {p : ℕ} [Fact p.Prime] (m : ℕ) {k : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) :
    ∃ μ : (GaloisField p m)ˣ, (μ : GaloisField p m) = (k : GaloisField p m) := by
  have hμ : (k : GaloisField p m) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (GaloisField p m) p]
    exact hk
  exact ⟨Units.mk0 _ hμ, rfl⟩

theorem natCard_galoisField_eq {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f) :
    Nat.card (GaloisField p f) = p ^ f :=
  GaloisField.card p f (by omega)

theorem nat_card_galoisField : Nat.card (GaloisField 2 4) = 16 := by
  rw [GaloisField.card 2 4 (by norm_num)]
  norm_num

theorem three_ne_zero_galoisField {p e : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    (3 : GaloisField p e) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff (GaloisField p e) p 3).mp (by exact_mod_cast h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp this)

theorem three_ne_zero_galoisField_of_three_lt (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (3 : GaloisField p 1) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : GaloisField p 1) = 0 := by exact_mod_cast h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (GaloisField p 1) p 3).mp h'
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

section

open Matrix
variable {p : ℕ} {f : ℕ} [Fact p.Prime]

theorem card_K (hq : 5 ≤ p ^ f) :
    Nat.card (GaloisField p (2 * f)) = (p ^ f) ^ 2 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hq
  rw [GaloisField.card p (2 * f) (by omega), ← pow_mul, mul_comm]

end

section

open scoped MatrixGroups
variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_galoisField_td4 (hp2 : p ≠ 2) (n : ℕ) : (2 : GaloisField p n) ≠ 0 := by
  have hK2 : ringChar (GaloisField p n) ≠ 2 := by
    rw [ringChar.eq (GaloisField p n) p]
    exact hp2
  exact Ring.two_ne_zero hK2

end

section

open scoped MatrixGroups
variable {p : ℕ} [Fact p.Prime] {e : ℕ}

set_option linter.unusedSectionVars false in
theorem odd_card_gf (hp2 : p ≠ 2) (hq : 5 ≤ p ^ e) : Odd (Nat.card (GaloisField p e)) := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hq
  rw [GaloisField.card p e he]
  exact (Nat.Prime.odd_of_ne_two Fact.out hp2).pow

end

section

open scoped MatrixGroups
variable {p : ℕ} {f : ℕ} [Fact p.Prime]

theorem odd_card_galoisField (hp : p ≠ 2) (hq : 5 ≤ p ^ f) : Odd (Nat.card (GaloisField p f)) := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hq
  rw [GaloisField.card p f hf]
  exact ((Fact.out : p.Prime).odd_of_ne_two hp).pow

end

section

open scoped MatrixGroups commutatorElement
variable {p : ℕ} {f : ℕ} [Fact p.Prime]

theorem four_le_natCard_galoisField (hq : 5 ≤ p ^ f) : 4 ≤ Nat.card (GaloisField p f) := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hq
  rw [GaloisField.card p f hf]
  omega

end

section

variable {p : ℕ} {f : ℕ} [Fact p.Prime]

theorem five_le_card_gf (hq : 5 ≤ p ^ f) : 5 ≤ Nat.card (GaloisField p f) := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hq
  rw [GaloisField.card p f hf]
  exact hq

end

section

theorem bmDPS_coe_conj_toGL (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (h : GL (Fin R') (GaloisField 2 f)) :
    ((MulAut.conj (Matrix.SpecialLinearGroup.toGL g)) h :
      Matrix (Fin R') (Fin R') (GaloisField 2 f)) =
    (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) *
      (h : Matrix (Fin R') (Fin R') (GaloisField 2 f)) *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f)) := by
  rw [MulAut.conj_apply, Units.val_mul, Units.val_mul,
    show (Matrix.SpecialLinearGroup.toGL g)⁻¹ = Matrix.SpecialLinearGroup.toGL g⁻¹ from
      (map_inv _ _).symm,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix g,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix g⁻¹]

theorem bmDPS_coe_conj_toGL_inv (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (h : GL (Fin R') (GaloisField 2 f)) :
    (((MulAut.conj (Matrix.SpecialLinearGroup.toGL g))⁻¹) h :
      Matrix (Fin R') (Fin R') (GaloisField 2 f)) =
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
      Matrix (Fin R') (Fin R') (GaloisField 2 f)) *
      (h : Matrix (Fin R') (Fin R') (GaloisField 2 f)) *
      (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) := by
  rw [MulAut.conj_inv_apply, Units.val_mul, Units.val_mul,
    show (Matrix.SpecialLinearGroup.toGL g)⁻¹ = Matrix.SpecialLinearGroup.toGL g⁻¹ from
      (map_inv _ _).symm,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix g,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix g⁻¹]

theorem bmDPS_dotProduct_mulVec_transpose (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (ψ w : Fin R' → GaloisField 2 f) :
    Matrix.mulVec (Matrix.transpose (g : Matrix (Fin R') (Fin R') (GaloisField 2 f))) ψ ⬝ᵥ w
      = ψ ⬝ᵥ Matrix.mulVec (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) w := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem bmDPS_exists_coord_ne_zero (R' f : ℕ) (φ : Fin R' → GaloisField 2 f)
    (hφ : φ ≠ 0) : ∃ i, φ i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hφ (funext h)

theorem bmDPS_exists_sl_map_vec (R' f : ℕ)
    (v₁ v₂ : Fin R' → GaloisField 2 f) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f), ∃ c : GaloisField 2 f,
      c ≠ 0 ∧
      Matrix.mulVec (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) v₁ = c • v₂ := by
  have : NeZero R' := ⟨fun h => hv₁ (by subst h; exact Subsingleton.elim _ _)⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (M := Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (Projectivization.mk (GaloisField 2 f) v₁ hv₁)
    (Projectivization.mk (GaloisField 2 f) v₂ hv₂)
  rw [Projectivization.smul_mk] at hg
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (GaloisField 2 f) (g • v₁) v₂ _ hv₂).mp hg
  exact ⟨g, (a : GaloisField 2 f), a.ne_zero, ha.symm⟩

theorem bmDPS_isUnit_det_of_mul_eq_one (f : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι (GaloisField 2 f)} (h : A * B = 1) : IsUnit A.det := by
  refine ⟨Units.mk A.det B.det ?_ ?_, rfl⟩
  · rw [← Matrix.det_mul, h, Matrix.det_one]
  · rw [mul_comm, ← Matrix.det_mul, h, Matrix.det_one]

theorem bmDPS_map_conj_mul (R' f : ℕ)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (X : Subgroup (GL (Fin R') (GaloisField 2 f))) :
    Subgroup.map (MulAut.conj (Matrix.SpecialLinearGroup.toGL (g₂ * g₁))).toMonoidHom X
      = Subgroup.map (MulAut.conj (Matrix.SpecialLinearGroup.toGL g₂)).toMonoidHom
          (Subgroup.map (MulAut.conj (Matrix.SpecialLinearGroup.toGL g₁)).toMonoidHom X) := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro y
  change MulAut.conj (Matrix.SpecialLinearGroup.toGL (g₂ * g₁)) y
      = MulAut.conj (Matrix.SpecialLinearGroup.toGL g₂)
          (MulAut.conj (Matrix.SpecialLinearGroup.toGL g₁) y)
  rw [MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, mul_inv_rev]
  group

theorem bmDPS_reindex_comp_symm (f : ℕ) {ι κ : Type*} (e : ι ≃ κ) (A : Matrix ι ι
    (GaloisField 2 f)) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
  ext i j
  simp [Matrix.reindex_apply]

theorem bmDPS_reindex_mul (f : ℕ) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A B : Matrix ι ι (GaloisField 2 f)) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  change (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) (A * B) =
    (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) A *
      (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) B
  rw [map_mul]

theorem bmDPS_reindex_one (f : ℕ) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    Matrix.reindex e e (1 : Matrix ι ι (GaloisField 2 f)) = 1 := by
  change (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e)
    (1 : Matrix ι ι (GaloisField 2 f)) = 1
  rw [map_one]

theorem bmDPS_reindex_transpose (f : ℕ) {ι κ : Type*} (e : ι ≃ κ)
    (A : Matrix ι ι (GaloisField 2 f)) :
    Matrix.transpose (Matrix.reindex e e A) = Matrix.reindex e e (Matrix.transpose A) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.transpose_apply]

theorem bmDPS_single_add_apply_self (R' f : ℕ) (i j : Fin R') (hij : i ≠ j) :
    (Pi.single j (1 : GaloisField 2 f) + Pi.single i 1 : Fin R' → GaloisField 2 f) j ≠ 0 := by
  have hji : j ≠ i := Ne.symm hij
  simp [Pi.single_eq_same, Pi.single_eq_of_ne, hji, one_ne_zero]

theorem bmDPS_single_apply_self (R' f : ℕ) (j : Fin R') :
    (Pi.single j (1 : GaloisField 2 f) : Fin R' → GaloisField 2 f) j ≠ 0 := by
  rw [Pi.single_eq_same]
  exact one_ne_zero

theorem bmDPS_single_dotProduct_vec (R' f : ℕ) (j : Fin R')
    (φ : Fin R' → GaloisField 2 f) :
    (Pi.single j (1 : GaloisField 2 f) : Fin R' → GaloisField 2 f) ⬝ᵥ φ = φ j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem bmDPS_smul_vecMulVec (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) (c : GaloisField 2 f) :
    c • Matrix.vecMulVec v φ = Matrix.vecMulVec (c • v) φ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem bmDPS_toGL_injective (R f : ℕ) :
    Function.Injective (Matrix.SpecialLinearGroup.toGL (n := Fin (R + 1))
      (R := GaloisField 2 f)) := by
  intro a b h
  exact Subtype.ext (congrArg (fun z : GL (Fin (R + 1)) (GaloisField 2 f) =>
    (z : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f))) h)

theorem bmDPS_transpose_mulVec_inv_transpose (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (φ : Fin R' → GaloisField 2 f) :
    Matrix.mulVec (Matrix.transpose (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)))
      (Matrix.mulVec (Matrix.transpose
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
          Matrix (Fin R') (Fin R') (GaloisField 2 f))) φ) = φ := by
  rw [Matrix.mulVec_mulVec,
    show Matrix.transpose (g : Matrix (Fin R') (Fin R') (GaloisField 2 f))
      * Matrix.transpose ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f)) = 1 from by
      rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one],
    Matrix.one_mulVec]

theorem bmDPS_vecMulVec_eq_replicate (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) :
    Matrix.vecMulVec v φ = Matrix.replicateCol (Fin 1) v * Matrix.replicateRow (Fin 1) φ := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]

theorem bmDPS_vecMulVec_mul_self (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) :
    Matrix.vecMulVec v φ * Matrix.vecMulVec v φ =
      (φ ⬝ᵥ v) • Matrix.vecMulVec v φ := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem bmSTS_card_galoisField_max (n : ℕ) : Nat.card (GaloisField 2 n) = 2 ^ max n 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · open Polynomial in
    have : IsSplittingField (ZMod 2) (GaloisField 2 0) (X ^ 2 ^ 0 - X : (ZMod 2)[X]) :=
      inferInstanceAs (IsSplittingField (ZMod 2) (SplittingField (X ^ 2 ^ 0 - X : (ZMod 2)[X])) _)
    have hadj := Polynomial.IsSplittingField.adjoin_rootSet (GaloisField 2 0)
      (Polynomial.X ^ 2 ^ 0 - Polynomial.X : (ZMod 2)[X])
    have h : (Polynomial.X ^ 2 ^ 0 - Polynomial.X : (ZMod 2)[X]) = 0 := by simp
    rw [h, Polynomial.rootSet_zero, Algebra.adjoin_empty] at hadj
    have hsurj : Function.Surjective (algebraMap (ZMod 2) (GaloisField 2 0)) := fun x =>
      Algebra.mem_bot.mp (hadj ▸ Algebra.mem_top)
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨(algebraMap (ZMod 2) _).injective, hsurj⟩),
      Nat.card_zmod]
    rfl
  · rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hn), GaloisField.card 2 n hn]

theorem bmdual_block12_mul_eq
    (f R r' : ℕ) (x : Matrix.SpecialLinearGroup (Fin (R + 1)) (GaloisField 2 f))
    (B : Matrix (Fin (R + 1)) (Fin (R + 1) ⊕ Fin r') (GaloisField 2 f))
    (h : Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) * B *
      Matrix.fromBlocks
        (Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin (R + 1)) (GaloisField 2 f)) :
          Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)))
        (0 : Matrix (Fin (R + 1)) (Fin r') (GaloisField 2 f))
        (0 : Matrix (Fin r') (Fin (R + 1)) (GaloisField 2 f))
        (1 : Matrix (Fin r') (Fin r') (GaloisField 2 f)) = B) :
    Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
        Matrix.of (fun a b => B a (Sum.inl b)) *
        Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin (R + 1)) (GaloisField 2 f)) :
          Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) =
      Matrix.of (fun a b => B a (Sum.inl b)) ∧
    Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
        Matrix.of (fun a c => B a (Sum.inr c)) =
      Matrix.of (fun a c => B a (Sum.inr c)) := by
  constructor
  · ext a b
    have hh := congrFun (congrFun h a) (Sum.inl b)
    have hkey : (Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
        B * Matrix.fromBlocks
          (Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin (R + 1))
            (GaloisField 2 f)) : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)))
          (0 : Matrix (Fin (R + 1)) (Fin r') (GaloisField 2 f))
          (0 : Matrix (Fin r') (Fin (R + 1)) (GaloisField 2 f))
          (1 : Matrix (Fin r') (Fin r') (GaloisField 2 f))) a (Sum.inl b) =
        (Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
          Matrix.of (fun a b => B a (Sum.inl b)) *
          Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin (R + 1))
            (GaloisField 2 f)) : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f))) a b := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
    rw [← hkey]
    simpa only [Matrix.of_apply] using hh
  · ext a c
    have hh := congrFun (congrFun h a) (Sum.inr c)
    have hkey : (Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
        B * Matrix.fromBlocks
          (Matrix.transpose ((x⁻¹ : Matrix.SpecialLinearGroup (Fin (R + 1))
            (GaloisField 2 f)) : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)))
          (0 : Matrix (Fin (R + 1)) (Fin r') (GaloisField 2 f))
          (0 : Matrix (Fin r') (Fin (R + 1)) (GaloisField 2 f))
          (1 : Matrix (Fin r') (Fin r') (GaloisField 2 f))) a (Sum.inr c) =
        (Matrix.transpose (x : Matrix (Fin (R + 1)) (Fin (R + 1)) (GaloisField 2 f)) *
          Matrix.of (fun a c => B a (Sum.inr c))) a c := by
      rw [Matrix.mul_apply]
      rw [Fintype.sum_eq_single (Sum.inr c) (fun k hk => by
        rcases k with i | c'
        · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero]
        · have hne : c' ≠ c := fun hh' => hk (by rw [hh'])
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hne, ite_false, mul_zero])]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_true, mul_one,
        Matrix.of_apply, Matrix.mul_apply]
    rw [← hkey]
    simpa only [Matrix.of_apply] using hh

theorem bmdual_reindex_add_smul (f : ℕ) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (c : GaloisField 2 f)
    (M : Matrix ι ι (GaloisField 2 f)) :
    Matrix.reindex e e (1 + c • M) = 1 + c • (Matrix.reindex e e M) := by
  change (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) (1 + c • M) =
    1 + c • Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e M
  rw [map_add, map_one, map_smul]

theorem bmdual_reindex_smul (f : ℕ) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (c : GaloisField 2 f)
    (A : Matrix ι ι (GaloisField 2 f)) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := by
  change (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) (c • A) =
    c • (Matrix.reindexAlgEquiv (GaloisField 2 f) (GaloisField 2 f) e) A
  rw [map_smul]

lemma bmsdm_r2_col_mul (f : ℕ) (A X : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))
    (j : Fin 2) :
    Matrix.col (A * X) j = A.mulVec (Matrix.col X j) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Matrix.row]

lemma bmsdm_r2_conj_toMonoidHom_apply (f : ℕ)
    (u t : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f)) :
    (MulEquiv.toMonoidHom (MulAut.conj u)) t = u * t * u⁻¹ := by
  exact MulAut.conj_apply u t

lemma bmsdm_r2_det_add_vecMulVec (f : ℕ) (Y : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))
    (u v : Fin 2 → (GaloisField 2 f)) :
    (Y + Matrix.vecMulVec u v).det =
      Y.det + ((Y 1 1 * u 0 - Y 0 1 * u 1) * v 0 + (Y 0 0 * u 1 - Y 1 0 * u 0) * v 1) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.vecMulVec, Matrix.of_apply]
  ring

lemma bmsdm_r2_family2_M_eq_zero_of_E11_E22 (f : ℕ) (w : Fin 2 → (GaloisField 2 f))
    (hE1 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) * (!![w 1 * w 0, w 1 * w 1; w
        0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) = 0)
    (hE2 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) * (!![w 1 * w 0, w 1 * w 1; w
        0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) = 0) :
    (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) = 0
        := by
  ext i j
  fin_cases i <;> fin_cases j
  · have h := congrFun (congrFun hE1 0) 0
    simpa [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply] using h
  · have h := congrFun (congrFun hE1 0) 1
    simpa [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply] using h
  · have h := congrFun (congrFun hE2 1) 0
    simpa [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply] using h
  · have h := congrFun (congrFun hE2 1) 1
    simpa [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply] using h

lemma bmsdm_r2_family2_M_ne_zero (f : ℕ) (w : Fin 2 → (GaloisField 2 f)) (hw : w ≠ 0) :
    (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) ≠ 0
        := by
  intro hM
  have h1 : w 1 = 0 := by
    have h := congrFun (congrFun hM 0) 1
    simp only [Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at h
    exact mul_self_eq_zero.mp h
  have h0 : w 0 = 0 := by
    have h := congrFun (congrFun hM 1) 0
    simp only [Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at h
    exact mul_self_eq_zero.mp h
  exact hw (funext fun i => by fin_cases i <;> simp [h0, h1])

lemma bmsdm_r2_family2_det (f : ℕ) (w : Fin 2 → (GaloisField 2 f)) (c : (GaloisField 2 f)) :
    (1 + c • (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2
        f))).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]; norm_num; ring_nf;
  rw [show (2 : GaloisField 2 f) = 0 from CharP.cast_eq_zero _ 2, mul_zero]; ring

lemma bmsdm_r2_family2_sq (f : ℕ) (w : Fin 2 → (GaloisField 2 f)) (c : (GaloisField 2 f)) :
    (1 + c • (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2) (GaloisField 2
        f))) * (1 + c • (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2)
            (GaloisField 2 f))) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Fin.reduceFinMk] <;>
    norm_num <;> ring_nf <;>
    rw [show (2 : GaloisField 2 f) = 0 from CharP.cast_eq_zero _ 2, mul_zero] <;> ring

lemma bmsdm_r2_fin2_dependent (f : ℕ) (u₁ u₂ : Fin 2 → GaloisField 2 f)
    (h₁ : u₁ ≠ 0) (_h₂ : u₂ ≠ 0)
    (h : (Matrix.of ![u₁, u₂]).det = 0) :
    ∃ c : GaloisField 2 f, u₂ = c • u₁ := by
  have h00 : u₁ 0 * u₂ 1 = u₁ 1 * u₂ 0 := by
    have h' := h
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h'
    linear_combination h'
  by_cases h0 : u₁ 0 = 0
  · have h1 : u₁ 1 ≠ 0 := by
      intro h1
      exact h₁ (funext fun i => by fin_cases i <;> simp [h0, h1])
    have h20 : u₂ 0 = 0 := by
      rw [h0, zero_mul] at h00
      exact (mul_eq_zero.mp h00.symm).resolve_left h1
    refine ⟨u₂ 1 / u₁ 1, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, h20, Pi.smul_apply, div_eq_mul_inv]
    field_simp [h1]
  · refine ⟨u₂ 0 / u₁ 0, funext fun i => ?_⟩
    fin_cases i <;> simp [Pi.smul_apply, div_eq_mul_inv]
    · field_simp
    · field_simp
      linear_combination h00

lemma bmsdm_r2_matrix_identity_family2 (f : ℕ) (w : Fin 2 → (GaloisField 2 f)) (c :
    (GaloisField 2 f))
    (Y : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) :
    Y + c • (Y 1 1 * w 0 - Y 1 0 * w 1) • Matrix.vecMulVec ![0, 1] w -
        c • (Y 0 0 * w 1 - Y 0 1 * w 0) • Matrix.vecMulVec ![1, 0] w =
      Y * (1 + c • (!![w 1 * w 0, w 1 * w 1; w 0 * w 0, w 0 * w 1] : Matrix (Fin 2) (Fin 2)
          (GaloisField 2 f))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.vecMulVec, Matrix.of_apply, Fin.sum_univ_two,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg, CharTwo.neg_eq] <;> norm_num <;> ring_nf

lemma bmsdm_r2_matrix_inv_coe (f : ℕ)
    (h : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f)) :
    ((h : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)))⁻¹ =
      (((h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f)) :
        Matrix (Fin 2) (Fin 2) (GaloisField 2 f))) := by
  rw [Matrix.inv_def, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.coe_inv]
  simp

lemma bmsdm_r2_mul_E11_eq_vecMulVec (f : ℕ) (g : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) :
    g * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) =
      Matrix.vecMulVec (fun i => g i 0) ![1, 0] := by
  ext i j
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec, Matrix.of_apply]

lemma bmsdm_r2_mul_E12_eq_vecMulVec (f : ℕ) (g : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) :
    g * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) =
      Matrix.vecMulVec (fun i => g i 0) ![0, 1] := by
  ext i j
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec, Matrix.of_apply]

lemma bmsdm_r2_rank1_decomp (f : ℕ) (A : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))
    (hA : A.det = 0) :
    ∃ u v : Fin 2 → GaloisField 2 f, A = Matrix.vecMulVec u v := by
  rw [Matrix.det_fin_two] at hA
  have h00 : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by linear_combination hA
  by_cases h : A 0 0 = 0
  · by_cases h01 : A 0 1 = 0
    · by_cases h10 : A 1 0 = 0
      · refine ⟨![0, 1], ![0, A 1 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMulVec, h, h01, h10]
      · refine ⟨![0, A 1 0], ![1, (A 1 0)⁻¹ * A 1 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMulVec, h, h01, h10]
    · have h10 : A 1 0 = 0 := by
        rcases mul_eq_zero.mp (by rw [h, zero_mul] at h00; exact h00.symm) with h' | h'
        · exact absurd h' h01
        · exact h'
      refine ⟨![A 0 1, A 1 1], ![0, 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec, h, h10]
  · refine ⟨![A 0 0, A 1 0], ![1, (A 0 0)⁻¹ * A 0 1], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec, h]; field_simp; linear_combination h00

lemma bmsdm_r2_rank1_dichotomy (f : ℕ)
    (u₁ u₂ v₁ v₂ : Fin 2 → (GaloisField 2 f))
    (h : (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).det = 0) :
    (Matrix.of ![u₁, u₂]).det = 0 ∨ (Matrix.of ![v₁, v₂]).det = 0 := by
  have hmul : Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂ =
      (Matrix.of ![u₁, u₂]).transpose * Matrix.of ![v₁, v₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose] at h
  exact mul_eq_zero.mp h

lemma bmsdm_r2_row_mul (f : ℕ) (X B : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))
    (i : Fin 2) :
    Matrix.row (X * B) i = B.transpose.mulVec (Matrix.row X i) := by
  ext j
  simp only [Matrix.row_apply, Matrix.mul_apply, Matrix.mulVec_apply, Matrix.transpose_apply,
    dotProduct, mul_comm]

lemma bmsdm_r2_transpose_mul_E (f : ℕ) (g : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) :
    (g * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))).transpose =
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) * g.transpose ∧
      (g * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f))).transpose =
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (GaloisField 2 f)) * g.transpose := by
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

lemma bmsdm_r2_transpose_vecMulVec (f : ℕ) (w v : Fin 2 → (GaloisField 2 f)) :
    (Matrix.vecMulVec w v).transpose = Matrix.vecMulVec v w := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.vecMulVec, Matrix.of_apply]
  exact mul_comm _ _

theorem card_SL2_sixteen :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 4)) = 4080 := by
  let : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  rw [Matrix.card_SL_field, hcard]
  decide

open Matrix in
theorem card_SL_five_two : Nat.card (SpecialLinearGroup (Fin 5) (GaloisField 2 1)) = 9999360 := by
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, GaloisField.card 2 1 one_ne_zero]
  decide

open scoped Matrix MatrixGroups in
theorem card_SL_three_two : Nat.card SL(3, GaloisField 2 1) = 168 := by
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, GaloisField.card 2 1 one_ne_zero]
  decide

theorem card_galoisField_mul (p f m : ℕ) [Fact p.Prime] (hf : 1 ≤ f) (hm : 1 ≤ m) :
    Nat.card (GaloisField p (m * f)) = (p ^ f) ^ m := by
  rw [GaloisField.card p (m * f) (Nat.mul_ne_zero (by omega) (by omega)), ← pow_mul, mul_comm]

theorem card_galoisField_three_three : Nat.card (GaloisField 3 3) = 27 := by
  rw [GaloisField.card 3 3 (by norm_num)]
  norm_num

theorem card_galoisField_three_two : Nat.card (GaloisField 3 2) = 9 := by
  rw [GaloisField.card 3 2 (by norm_num)]
  norm_num

theorem card_galoisField_two_mul' {f : ℕ} (hf : 1 ≤ f) :
    Nat.card (GaloisField 2 (2 * f)) = (2 ^ f) ^ 2 := by
  rw [GaloisField.card 2 (2 * f) (by omega), ← pow_mul, mul_comm]

theorem card_galoisField_two_one : Nat.card (GaloisField 2 1) = 2 := by
  simpa using GaloisField.card 2 1 one_ne_zero

theorem card_galoisField_two_three : Nat.card (GaloisField 2 3) = 8 := by
  rw [GaloisField.card 2 3 (by norm_num)]
  norm_num

theorem card_galoisField_two_zero : Nat.card (GaloisField 2 0) = 2 := by
  have hs : Polynomial.IsSplittingField (ZMod 2) (GaloisField 2 0)
      (Polynomial.X ^ 2 ^ 0 - Polynomial.X : Polynomial (ZMod 2)) :=
    inferInstanceAs (Polynomial.IsSplittingField (ZMod 2)
      (Polynomial.SplittingField (Polynomial.X ^ 2 ^ 0 - Polynomial.X : Polynomial (ZMod 2))) _)
  have h := hs.adjoin_rootSet
  rw [pow_zero, pow_one, sub_self, Polynomial.rootSet_zero, Algebra.adjoin_empty] at h
  have hbij : Function.Bijective (algebraMap (ZMod 2) (GaloisField 2 0)) :=
    ⟨(algebraMap (ZMod 2) (GaloisField 2 0)).injective, fun x =>
      Algebra.mem_bot.mp (h ▸ Algebra.mem_top)⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_zmod]

theorem card_sl2_gf4 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2)) = 60 := by
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  classical
  rw [Matrix.card_SL_field, hK]
  decide

open scoped Matrix MatrixGroups in
theorem card_sl2_nine : Nat.card (SL(2, GaloisField 3 2)) = 720 := by
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]
    norm_num
  rw [Matrix.card_SL_field, Fin.prod_univ_two, hK]
  norm_num

open scoped Matrix MatrixGroups in
theorem card_specialLinearGroup_four_two : Nat.card SL(4, GaloisField 2 1) = 20160 := by
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, GaloisField.card 2 1 one_ne_zero]
  decide

theorem card_specialLinear_two_galoisField_one :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1)) = 6 := by
  let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 1) = 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 1 one_ne_zero, pow_one]
  rw [Matrix.card_SL_field 2, hq, Fin.prod_univ_two]
  decide

theorem card_units_ggSL9 : Nat.card (GaloisField 2 3)ˣ = 7 := by
  rw [Nat.card_units, GaloisField.card 2 3 (by norm_num)]; norm_num

open scoped MatrixGroups in
set_option linter.unusedSectionVars false in
theorem center_sl_three_eq_bot : Subgroup.center SL(3, GaloisField 3 1) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr3 : r ^ 3 = 1 := by simpa using hr
  have h3 : (r - 1) ^ 3 = 0 := by
    rw [sub_pow_char (p := 3), hr3, one_pow, sub_self]
  have h1 : r = 1 := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h3)
  subst h1
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hrA]
  simp

theorem det_eq_one_gfTwo (A : GL (Fin 4) (GaloisField 2 1)) :
    (A : Matrix (Fin 4) (Fin 4) (GaloisField 2 1)).det = 1 := by
  have hcard : Nat.card (GaloisField 2 1) = 2 := by
    have := GaloisField.card 2 1 one_ne_zero
    simpa using this
  have h1 : Nat.card (GaloisField 2 1)ˣ = 1 := by rw [Nat.card_units, hcard]
  have hsub := (Nat.card_eq_one_iff_unique.1 h1).1
  have : Matrix.GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
  exact congrArg Units.val this

theorem excU7Cover_card_field (f : ℕ) (hf : 1 ≤ f) :
    Nat.card (GaloisField 2 (2 * f)) = (2 ^ f) ^ 2 := by
  rw [GaloisField.card 2 (2 * f) (by omega), ← pow_mul, mul_comm]

theorem exists_finset_card_four_galoisField {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Finset (GaloisField 2 n), s.card = 4 := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 n (by omega)
  have h2 : 4 ≤ Fintype.card (GaloisField 2 n) := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (GaloisField 2 n))) (n := 4) (by simpa using h2)
  exact ⟨t, ht⟩

lemma fk_one_ne_neg_one : (1 : GaloisField 3 1) ≠ -1 := by
  intro h
  have h2 : (2 : GaloisField 3 1) = 0 := by
    have hh := congrArg (fun x : GaloisField 3 1 => x + 1) h
    rw [show (2 : GaloisField 3 1) = 1 + 1 by ring]
    simpa using hh
  have hd := (CharP.cast_eq_zero_iff (GaloisField 3 1) 3 2).mp h2
  norm_num at hd

theorem four_le_card_gf : 4 ≤ Nat.card (GaloisField 2 2) := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

theorem galoisField_pow_card {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (z : GaloisField p n) : z ^ p ^ n = z := by
  have := Fintype.ofFinite (GaloisField p n)
  have hcard := GaloisField.card p n hn
  rw [Nat.card_eq_fintype_card] at hcard
  rw [← hcard]
  exact FiniteField.pow_card z

theorem gf2_add_self (x : GaloisField 2 1) : x + x = 0 := by
  have h2 : (2 : GaloisField 2 1) = 0 := CharTwo.two_eq_zero
  calc x + x = (2 : ℕ) • x := (two_nsmul x).symm
    _ = (2 : GaloisField 2 1) • x := nsmul_eq_mul 2 x
    _ = 0 := by rw [h2, zero_smul]

theorem gf2_eq_zero_or_one (x : GaloisField 2 1) : x = 0 ∨ x = 1 := by
  set e := GaloisField.equivZmodP 2 with he
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h (e x) with h0 | h1
  · left
    rw [← e.symm_apply_apply x, h0, map_zero]
  · right
    rw [← e.symm_apply_apply x, h1, map_one]

theorem gf2_one_add_one : (1 : GaloisField 2 1) + 1 = 0 := by
  rw [one_add_one_eq_two]
  exact CharP.cast_eq_zero (GaloisField 2 1) 2

theorem ggKGCent_exists_units_ne_one {f : ℕ} (hf : 2 ≤ f) :
    ∃ s : (GaloisField 2 f)ˣ, s ≠ 1 := by
  have h4 : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hcard : 1 < Nat.card (GaloisField 2 f)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 f (by omega)]
    omega
  have : Nontrivial (GaloisField 2 f)ˣ := Finite.one_lt_card_iff_nontrivial.mp hcard
  exact exists_ne 1

theorem ggSecFiveBFour_le_card_galois {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ Nat.card (GaloisField 2 n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [GaloisField.card 2 n (by omega)]
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

open scoped MatrixGroups commutatorElement in
open Subgroup in
theorem isSimpleGroup_psl_pt {q m : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) (hm : 3 ≤ m) :
    IsSimpleGroup PSL(2, GaloisField q m) := by
  refine Matrix.ProjectiveSpecialLinearGroup.rank_two_simple ?_
  rw [GaloisField.card q m (by omega)]
  have h := Nat.pow_le_pow_right (by omega : q > 0) (by omega : 1 ≤ m)
  rw [Nat.pow_one] at h
  omega

theorem isSimpleGroup_psl_two_galoisField_two :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 2)) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by
    rw [GaloisField.card 2 2 (by norm_num)]; norm_num)

theorem nonempty_ringEquiv_galoisField_three : Nonempty (ZMod 3 ≃+* GaloisField 3 1) := by
  have : Fintype (GaloisField 3 1) := Fintype.ofFinite (GaloisField 3 1)
  refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
  rw [ZMod.card, ← Nat.card_eq_fintype_card, GaloisField.card 3 1 one_ne_zero]
  norm_num

theorem odd_card_galoisField_of_ne_two {r e : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (he : 1 ≤ e) : Odd (Nat.card (GaloisField r e)) := by
  rw [GaloisField.card r e (by omega)]
  exact (Fact.out (p := r.Prime)).odd_of_ne_two hr2 |>.pow

lemma rckRPfe_J_eq_matJ {n f : ℕ} :
    (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) =
      Matrix.J (Fin n) (GaloisField 2 f) := by
  have hneg : (-1 : Matrix (Fin n) (Fin n) (GaloisField 2 f)) = 1 := by
    ext i j
    simp [CharTwo.neg_eq]
  rw [Matrix.J, Matrix.fromBlocks_inj]
  exact ⟨rfl, hneg.symm, hneg, rfl⟩

theorem three_dvd_card_sub_one {f : ℕ} (hf : 1 ≤ f) (h3 : 3 ∣ 2 ^ f + 1) :
    3 ∣ Nat.card (GaloisField 2 (2 * f)) - 1 := by
  have hcard : Nat.card (GaloisField 2 (2 * f)) = (2 ^ f) ^ 2 := by
    rw [GaloisField.card 2 (2 * f) (by omega), ← pow_mul, mul_comm]
  have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  have h : (2 ^ f) ^ 2 - 1 = (2 ^ f + 1) * (2 ^ f - 1) := by
    generalize 2 ^ f = m at h1 ⊢
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : (k + 1) ^ 2 = (k + 1 + 1) * k + 1 := by ring
    omega
  rw [hcard, h]
  exact Dvd.dvd.mul_right h3 _

theorem three_eq_zero_three : (3 : GaloisField 3 1) = 0 := by
  have := CharP.cast_eq_zero (GaloisField 3 1) 3
  exact_mod_cast this

end

end CFSG

end

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_single_add_dotProduct (R' f : ℕ) (i j : Fin R')
    (φ : Fin R' → GaloisField 2 f) :
    (Pi.single j (1 : GaloisField 2 f) + Pi.single i 1 : Fin R' → GaloisField 2 f) ⬝ᵥ φ
      = φ j + φ i := by
  rw [add_dotProduct, bmDPS_single_dotProduct_vec, bmDPS_single_dotProduct_vec]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_transpose_inv_ne_zero (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (φ : Fin R' → GaloisField 2 f) (hφ : φ ≠ 0) :
    Matrix.mulVec (Matrix.transpose
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f))) φ ≠ 0 := by
  intro hzero
  refine hφ ?_
  have hcomp := bmDPS_transpose_mulVec_inv_transpose R' f g φ
  rw [hzero, Matrix.mulVec_zero] at hcomp
  exact hcomp.symm

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_det_one_add_vecMulVec (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) :
    (1 + Matrix.vecMulVec v φ).det = 1 + φ ⬝ᵥ v := by
  rw [bmDPS_vecMulVec_eq_replicate]
  rw [Matrix.det_one_add_mul_comm (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) φ), Matrix.det_unique]
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol,
    Matrix.replicateRow, dotProduct]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_transpose_vecMulVec_phi (R' f : ℕ) (j : Fin R')
    (φ w : Fin R' → GaloisField 2 f) :
    Matrix.mulVec (Matrix.transpose (1 + Matrix.vecMulVec φ w :
        Matrix (Fin R') (Fin R') (GaloisField 2 f)))
        (Pi.single j (1 : GaloisField 2 f)) =
      Pi.single j (1 : GaloisField 2 f) + (φ j) • w := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    show φ ⬝ᵥ (Pi.single j (1 : GaloisField 2 f) : Fin R' → GaloisField 2 f) = φ j from by
      rw [dotProduct_comm]; exact bmDPS_single_dotProduct_vec R' f j φ]
  simp only [op_smul_eq_smul]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_rank_conj_eq (f : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P Pinv : Matrix ι ι (GaloisField 2 f)} (hPP : P * Pinv = 1) (hPinvP : Pinv * P = 1) :
    (Pinv * A * P).rank = A.rank := by
  have hPunit : IsUnit P.det := bmDPS_isUnit_det_of_mul_eq_one f hPP
  have hPinvunit : IsUnit Pinv.det := bmDPS_isUnit_det_of_mul_eq_one f hPinvP
  rw [Matrix.rank_mul_eq_left_of_isUnit_det P (Pinv * A) hPunit,
    Matrix.rank_mul_eq_right_of_isUnit_det Pinv A hPinvunit]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_transpose_inv_dot_mulVec (R' f : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f))
    (φ v : Fin R' → GaloisField 2 f) :
    Matrix.mulVec (Matrix.transpose
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin R') (GaloisField 2 f)) :
        Matrix (Fin R') (Fin R') (GaloisField 2 f))) φ ⬝ᵥ
      Matrix.mulVec (g : Matrix (Fin R') (Fin R') (GaloisField 2 f)) v = φ ⬝ᵥ v := by
  rw [← bmDPS_dotProduct_mulVec_transpose,
    bmDPS_transpose_mulVec_inv_transpose]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.Quasithin.S1421L2Two

public theorem card_nonzero_vectors :
    Nat.card {v : Fin 2 → GaloisField 2 1 // v ≠ 0} = 3 := by
  classical
  let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 1) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact card_galoisField_two_one
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card {v : Fin 2 → GaloisField 2 1 // v ≠ 0} =
      Fintype.card (Fin 2 → GaloisField 2 1) -
        Fintype.card {v : Fin 2 → GaloisField 2 1 // v = 0} :=
    Fintype.card_subtype_compl (fun v : Fin 2 → GaloisField 2 1 => v = 0)
  rw [h1, Fintype.card_subtype_eq, Fintype.card_fun, hq, Fintype.card_fin]
  norm_num

end CFSG.Quasithin.S1421L2Two

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_exists_u_dot_ne_zero (R' f : ℕ) (j : Fin R') (φ : Fin R' → GaloisField 2 f)
    (hφ : φ ≠ 0) : ∃ u : Fin R' → GaloisField 2 f, u j ≠ 0 ∧ u ⬝ᵥ φ ≠ 0 := by
  by_cases hj : φ j = 0
  · obtain ⟨i, hi⟩ := bmDPS_exists_coord_ne_zero R' f φ hφ
    have hij : i ≠ j := fun h => hi (by rw [h]; exact hj)
    refine ⟨Pi.single j (1 : GaloisField 2 f) + Pi.single i 1, ?_, ?_⟩
    · exact bmDPS_single_add_apply_self R' f i j hij
    · rw [bmDPS_single_add_dotProduct R' f i j φ, hj, zero_add]
      exact hi
  · refine ⟨Pi.single j (1 : GaloisField 2 f), bmDPS_single_apply_self R' f j, ?_⟩
    rw [bmDPS_single_dotProduct_vec R' f j φ]
    exact hj

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_det_one_add_smul_vecMulVec (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) (h : φ ⬝ᵥ v = 0) (c : GaloisField 2 f) :
    (1 + c • Matrix.vecMulVec v φ).det = 1 := by
  rw [bmDPS_smul_vecMulVec, bmDPS_det_one_add_vecMulVec, dotProduct_smul, h, smul_zero, add_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_det_one_add_vecMulVec_phi (R' f : ℕ)
    (φ w : Fin R' → GaloisField 2 f) (h : w ⬝ᵥ φ = 0) :
    (1 + Matrix.vecMulVec φ w : Matrix (Fin R') (Fin R') (GaloisField 2 f)).det = 1 := by
  rw [bmDPS_det_one_add_vecMulVec, h, add_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_generators_subset_range_toGL (R f : ℕ)
    (v φ : Fin R → GaloisField 2 f) (h : φ ⬝ᵥ v = 0) :
    {g : GL (Fin R) (GaloisField 2 f) | ∃ c : GaloisField 2 f,
      (g : Matrix (Fin R) (Fin R) (GaloisField 2 f)) = 1 + c • Matrix.vecMulVec v φ} ⊆
      (Matrix.SpecialLinearGroup.toGL (n := Fin R) (R := GaloisField 2 f)).range := by
  rintro g ⟨c, hg⟩
  rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  change Matrix.GeneralLinearGroup.det g = 1
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, hg]
  simpa using bmDPS_det_one_add_smul_vecMulVec R f v φ h c

end CFSG.StandardType.ClassicalPosition
