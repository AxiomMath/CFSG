module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Order.Lemmas
public import Init.Data.Rat.Basic
public import Init.Data.Sum.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Rank`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Rank` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type*} [Field F]

theorem rank_fromBlocks_one_zero (r s : ℕ) :
    (fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)).rank = r := by
  classical
  have h : (fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 (0 : Matrix (Fin s) (Fin s) F)) =
      diagonal (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin s => (0 : F))) := by
    rw [← fromBlocks_diagonal, diagonal_one, diagonal_zero]
  rw [h, rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  simp

end

section

theorem bmDPS_rank_one_eq_vecMulVec {m n : Type*} [Fintype m]
    [Fintype n] (F : Type) [Field F]
    (A : Matrix m n F) (hA : A.rank ≤ 1) :
    ∃ v : m → F, ∃ φ : n → F, A = Matrix.vecMulVec v φ := by
  classical
  by_cases hA0 : A = 0
  · subst hA0
    exact ⟨0, 0, by ext i j; simp [Matrix.vecMulVec]⟩
  · obtain ⟨i, hi⟩ : ∃ i, A.row i ≠ 0 := by
      by_contra h
      push Not at h
      exact hA0 (by ext k l; simpa using congrFun (h k) l)
    have hrank : A.rank = Module.finrank F (Submodule.span F (Set.range A.row)) :=
      (Matrix.finrank_span_range_row A).symm
    have hle1 : Module.finrank F (Submodule.span F (Set.range A.row)) ≤ 1 := by
      rw [← hrank]; exact hA
    have hspan_le : Submodule.span F ({A.row i} : Set (n → F)) ≤
        Submodule.span F (Set.range A.row) := by
      apply Submodule.span_le.mpr
      rintro x rfl
      exact Submodule.subset_span ⟨i, rfl⟩
    have hfr : Module.finrank F (Submodule.span F ({A.row i} : Set (n → F))) = 1 := by
      have hsp : Submodule.span F ({A.row i} : Set (n → F)) = F ∙ A.row i := rfl
      rw [hsp]
      exact finrank_span_singleton hi
    have hspan_eq : Submodule.span F ({A.row i} : Set (n → F)) =
        Submodule.span F (Set.range A.row) :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by rw [hfr]; exact hle1)
    have hrow : ∀ k, ∃ c : F, c • A.row i = A.row k := by
      intro k
      have hmem : A.row k ∈ Submodule.span F (Set.range A.row) := Submodule.subset_span ⟨k, rfl⟩
      rw [← hspan_eq] at hmem
      change A.row k ∈ F ∙ A.row i at hmem
      rwa [Submodule.mem_span_singleton] at hmem
    choose v hv using hrow
    exact ⟨v, fun l => A i l, by
      ext k l
      have h := congrFun (hv k) l
      simpa [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul] using h.symm⟩

lemma bmsdopx_rank_eq_finrank_range {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (e : Matrix ι ι F) :
    e.rank = Module.finrank F (LinearMap.range (Matrix.toLin' e)) := by
  rw [Matrix.toLin'_apply' e, Matrix.range_mulVecLin e]
  rw [← Matrix.rank_transpose e, ← Matrix.finrank_span_range_row (Matrix.transpose e)]
  rw [show (Matrix.transpose e).row = Matrix.col e from by ext i j; rfl]

lemma brd_rank_fromBlocks_one_zero (F : Type) [Field F] (r s : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)).rank = r := by
  classical
  have h : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)) =
      Matrix.diagonal (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin s => (0 : F))) := by
    rw [← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, Matrix.diagonal_zero]
  rw [h, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  simp

theorem exists_vecMulVec_of_rank_rat_le_one {r : ℕ} (T : Matrix (Fin r) (Fin r) ℤ)
    (hT : T ≠ 0) (hrank : (T.map (Int.castRingHom ℚ)).rank ≤ 1) :
    ∃ u c : Fin r → ℤ, u ≠ 0 ∧ c ≠ 0 ∧
      (∀ d : ℤ, (∀ j, d ∣ u j) → d = 1 ∨ d = -1) ∧
      T = Matrix.vecMulVec u c := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, T.col j ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (by ext i j; simpa using congrFun (h j) i)
  let v : Fin r → ℤ := T.col j₀
  have hv : v ≠ 0 := hj₀
  obtain ⟨u, huv, hugcd⟩ := Finset.extract_gcd (s := Finset.univ) v ⟨j₀, Finset.mem_univ j₀⟩
  let G : ℤ := Finset.univ.gcd v
  have hG : G ≠ 0 := by
    intro h0
    exact hv (funext fun j => (Finset.gcd_eq_zero_iff.mp h0) j (Finset.mem_univ j))
  have hu : u ≠ 0 := by
    intro h
    apply hv
    funext j
    rw [huv j (Finset.mem_univ j), h]
    simp
  have hprim : ∀ d : ℤ, (∀ j, d ∣ u j) → d = 1 ∨ d = -1 := by
    intro d hd
    have h1 : d ∣ (1 : ℤ) := by
      have h := Finset.dvd_gcd (s := Finset.univ) (f := u) (fun j _ => hd j)
      rwa [hugcd] at h
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h1)
  let TQ : Matrix (Fin r) (Fin r) ℚ := T.map (Int.castRingHom ℚ)
  let W : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (Set.range TQ.col)
  have hWle : Module.finrank ℚ W ≤ 1 := by
    rw [show Module.finrank ℚ W = TQ.rank from (Matrix.finrank_span_range_col TQ).symm]
    exact hrank
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.mp hWle
  let w₀ : W := ⟨TQ.col j₀, Submodule.subset_span ⟨j₀, rfl⟩⟩
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    have hval : TQ.col j₀ = 0 := congrArg Subtype.val h
    apply hv
    funext a
    have hthis := congrFun hval a
    change (v a : ℚ) = 0 at hthis
    exact_mod_cast hthis
  obtain ⟨a, ha⟩ := hv₀ w₀
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul] at ha
    exact hw₀_ne ha.symm
  have hcol : ∀ k, ∃ q : ℚ, TQ.col k = q • TQ.col j₀ := by
    intro k
    let wk : W := ⟨TQ.col k, Submodule.subset_span ⟨k, rfl⟩⟩
    obtain ⟨b, hb⟩ := hv₀ wk
    refine ⟨b * a⁻¹, ?_⟩
    have hbval : b • (v₀ : Fin r → ℚ) = TQ.col k := congrArg Subtype.val hb
    have haval : a • (v₀ : Fin r → ℚ) = TQ.col j₀ := congrArg Subtype.val ha
    have hv0 : (v₀ : Fin r → ℚ) = a⁻¹ • TQ.col j₀ := by
      rw [← haval]
      exact (inv_smul_smul₀ ha_ne (v₀ : Fin r → ℚ)).symm
    rw [← hbval, hv0, smul_smul]
  choose q hq using hcol
  let uQ : Fin r → ℚ := fun a => (u a : ℚ)
  have huvQ : TQ.col j₀ = (G : ℚ) • uQ := by
    funext a
    change (v a : ℚ) = (G : ℚ) * (u a : ℚ)
    rw [huv a (Finset.mem_univ a)]
    push_cast
    ring
  have hcolQ : ∀ k, TQ.col k = (q k * (G : ℚ)) • uQ := by
    intro k
    rw [hq k, huvQ, smul_smul]
  have hcolQ_comp : ∀ k a, (T a k : ℚ) = (q k * (G : ℚ)) * (u a : ℚ) := by
    intro k a
    have h := congrFun (hcolQ k) a
    change (T a k : ℚ) = (q k * (G : ℚ)) * (u a : ℚ) at h
    exact h
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin r)) u
  have hg1 : ∑ a : Fin r, u a * g a = 1 := by
    have h1 : ∑ a ∈ Finset.univ, u a * g a = 1 := by rw [← hg, hugcd]
    simpa using h1
  let c : Fin r → ℤ := fun k => ∑ a, T a k * g a
  have hcQ : ∀ k, ((c k : ℤ) : ℚ) = q k * (G : ℚ) := by
    intro k
    have hsum1 : ((∑ a, T a k * g a : ℤ) : ℚ) =
        (q k * (G : ℚ)) * ((∑ a, u a * g a : ℤ) : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcolQ_comp k a]
      ring
    change ((∑ a, T a k * g a : ℤ) : ℚ) = q k * (G : ℚ)
    rw [hsum1, hg1]
    ring
  have hTcol : ∀ k, T.col k = c k • u := by
    intro k
    funext a
    show T a k = c k * u a
    have hq_eq : ((T a k : ℤ) : ℚ) = ((c k * u a : ℤ) : ℚ) := by
      push_cast
      rw [hcolQ_comp k a, hcQ k]
    exact_mod_cast hq_eq
  refine ⟨u, c, hu, ?_, hprim, ?_⟩
  · intro hc0
    apply hT
    ext i j
    have h1 := congrFun (hTcol j) i
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hcj : c j = 0 := by simp [hc0]
    rw [h1, hcj, zero_mul]
    rfl
  · ext i j
    have h1 := congrFun (hTcol j) i
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    simp [Matrix.vecMulVec_apply, mul_comm]

open Matrix in
theorem ggJSf2a_rank_fromBlocks_one_zero {F : Type*} [Field F] {r s : ℕ} :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)).rank = r := by
  classical
  have h : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)) =
      diagonal (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin s => (0 : F))) := by
    rw [← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, Matrix.diagonal_zero]
  rw [h, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  simp

open Matrix Classical in
lemma ggJSt1_rank_fromBlocks_one_zero {F : Type} [Field F] {r s : ℕ} :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)).rank = r := by
  classical
  have h : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)) =
      diagonal (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin s => (0 : F))) := by
    rw [← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, Matrix.diagonal_zero]
  rw [h, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  simp

lemma ggOmW2_rank_eq_finrank_range_toLin' {F : Type} [Field F] {m n : Type}
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n F) :
    M.rank = Module.finrank F (LinearMap.range (Matrix.toLin' M)) := by
  rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun F m) (Pi.basisFun F n),
    Matrix.toLin_eq_toLin']

lemma nbrPSp_rank_le_two_of_mulVec_mem {n : ℕ} {F : Type} [Field F] [DecidableEq F]
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (a₁ a₂ : Fin n ⊕ Fin n → F)
    (h : ∀ x, Matrix.mulVec A x ∈ Submodule.span F ({a₁, a₂} : Set (Fin n ⊕ Fin n → F))) :
    Matrix.rank A ≤ 2 := by
  have hrange : A.mulVecLin.range ≤ Submodule.span F ({a₁, a₂} : Set (Fin n ⊕ Fin n → F)) := by
    rintro y ⟨x, rfl⟩
    simpa [Matrix.mulVecLin_apply] using h x
  have h1 : Module.finrank F ↥(A.mulVecLin.range) ≤
      Module.finrank F ↥(Submodule.span F ({a₁, a₂} : Set (Fin n ⊕ Fin n → F))) :=
    Submodule.finrank_mono hrange
  have h2 : Module.finrank F ↥(Submodule.span F ({a₁, a₂} : Set (Fin n ⊕ Fin n → F))) ≤ 2 := by
    have hc := finrank_span_le_card (R := F) ({a₁, a₂} : Set (Fin n ⊕ Fin n → F))
    refine le_trans hc ?_
    rw [show ({a₁, a₂} : Set (Fin n ⊕ Fin n → F)).toFinset
        = ({a₁, a₂} : Finset (Fin n ⊕ Fin n → F)) by simp]
    exact le_trans (Finset.card_insert_le a₁ {a₂}) (by simp)
  rw [← Matrix.finrank_range_mulVecLin]
  exact le_trans h1 h2

lemma nbrpom_rank_pos {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {M : Matrix ι ι F} (hM : M ≠ 1) : 1 ≤ Matrix.rank (M - 1) := by
  have hAne : M - 1 ≠ 0 := by
    intro h0; exact hM (sub_eq_zero.mp h0)
  have hrange_ne : (M - 1).mulVecLin.range ≠ ⊥ := by
    intro hbot
    apply hAne
    ext i j
    have hmem : (M - 1).mulVec (Pi.single j 1) ∈ (M - 1).mulVecLin.range :=
      LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩
    rw [hbot] at hmem
    have hz : (M - 1).mulVec (Pi.single j 1) = 0 := by simpa using hmem
    have := congrFun hz i
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using this
  rw [← Matrix.finrank_range_mulVecLin, Nat.one_le_iff_ne_zero]
  intro hzero
  exact hrange_ne (Submodule.finrank_eq_zero.mp hzero)

lemma o5b_rank_add_idem {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {e f : Matrix ι ι F} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    Matrix.rank (e + f) = Matrix.rank e + Matrix.rank f := by
  have hee : e * e = e := he.eq
  have hff : f * f = f := hf.eq
  have hsup : LinearMap.range ((e + f).mulVecLin) =
      LinearMap.range e.mulVecLin ⊔ LinearMap.range f.mulVecLin := by
    apply le_antisymm
    · rintro w ⟨v, hv⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec] at hv
      rw [← hv]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨v, Matrix.mulVecLin_apply e v⟩))
        (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨v, Matrix.mulVecLin_apply f v⟩))
    · refine sup_le ?_ ?_
      · rintro w ⟨v, hv⟩
        refine LinearMap.mem_range.mpr ⟨e.mulVec v, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hee, hfe, Matrix.zero_mulVec, add_zero]
        rw [Matrix.mulVecLin_apply] at hv
        exact hv
      · rintro w ⟨v, hv⟩
        refine LinearMap.mem_range.mpr ⟨f.mulVec v, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hff, hef, Matrix.zero_mulVec, zero_add]
        rw [Matrix.mulVecLin_apply] at hv
        exact hv
  have hker : LinearMap.range f.mulVecLin ≤ LinearMap.ker e.mulVecLin := by
    rintro w ⟨v, hv⟩
    rw [← hv, LinearMap.mem_ker]
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, hef]
    simp
  have h_inf : LinearMap.range e.mulVecLin ⊓ LinearMap.range f.mulVecLin = ⊥ := by
    apply le_antisymm _ bot_le
    rintro w ⟨hwe, hwf⟩
    rw [Submodule.mem_bot]
    have hw0 : e.mulVec w = 0 := by
      have h := hker hwf
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h
    obtain ⟨v, hv⟩ := hwe
    have hweq : w = e.mulVec w := by
      rw [← hv]
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hee]
    rw [hweq]
    exact hw0
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range e.mulVecLin) (LinearMap.range f.mulVecLin)
  rw [h_inf, finrank_bot, add_zero] at hfin
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, hsup]
  exact hfin

theorem rank_eq_finrank_range_toLin' {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n F) :
    M.rank = Module.finrank F (LinearMap.range (Matrix.toLin' M)) := by
  rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun F m) (Pi.basisFun F n),
    Matrix.toLin_eq_toLin']

theorem rank_vecMulVec_eq_one_KF {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
    (w : ι → K) (v : κ → K) (i : ι) (j : κ) (hij : w i * v j ≠ 0) :
    (Matrix.vecMulVec w v).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le w v) ?_
  have hdet : ((Matrix.vecMulVec w v).submatrix (fun _ : Fin 1 => i)
      (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa [Matrix.vecMulVec_apply] using hij
  have h := Matrix.rank_submatrix_le (Matrix.vecMulVec w v) (fun _ : Fin 1 => i)
    (fun _ : Fin 1 => j)
  rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (isUnit_iff_ne_zero.mpr hdet))] at h
  simpa using h

open Matrix in
theorem sp_rank_vecMulVec_eq_one {K : Type} [Field K] {n : ℕ} {a b : Fin n → K} (ha : a ≠ 0)
    (hb : b ≠ 0) : (vecMulVec a b).rank = 1 := by
  apply le_antisymm (rank_vecMulVec_le a b)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [← finrank_span_range_col, Submodule.finrank_eq_zero] at h0
  have hcol : (vecMulVec a b).col j ∈ Submodule.span K (Set.range (vecMulVec a b).col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [h0, Submodule.mem_bot] at hcol
  apply ha
  have h1 : b j • a = 0 := by
    rw [← hcol]
    ext i
    simp [vecMulVec_apply, mul_comm]
  exact (smul_eq_zero.1 h1).resolve_left hj

theorem timti_rank_eq_zero_imp {F : Type} [Field F] {ι : Type}
    [Fintype ι] [DecidableEq ι] {N : Matrix ι ι F} (h : N.rank = 0) : N = 0 := by
  have h1 : LinearMap.range N.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 ((Matrix.finrank_range_mulVecLin N).trans h)
  ext i j
  have h2 : N.mulVec (Pi.single j 1) ∈ LinearMap.range N.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [h1, Submodule.mem_bot] at h2
  have := congrFun h2 i
  simpa [Matrix.mulVec_single_one] using this

section

open scoped Matrix
open Module
variable {K : Type*} [Field K] {n : ℕ}

theorem card_le_rank {A : Matrix (Fin n) (Fin n) K} {ι : Type*} [Fintype ι] (f : ι → Fin n)
    (h : LinearIndependent K fun i => A (f i)) : Fintype.card ι ≤ A.rank := by
  rw [← Matrix.finrank_span_range_row]
  let b : ι → Submodule.span K (Set.range A.row) :=
    fun i => ⟨A (f i), Submodule.subset_span ⟨f i, rfl⟩⟩
  have hb : LinearIndependent K ((Submodule.span K (Set.range A.row)).subtype ∘ b) := h
  exact (LinearIndependent.of_comp _ hb).fintype_card_le_finrank

end

end

end CFSG

end

namespace CFSG.StandardType.ClassicalPosition

public lemma brd_rank_map_ringHom {F E : Type} [Field F] [Field E] (φ : F →+* E) {m : Type}
    [Fintype m] [DecidableEq m] (M : Matrix m m F) : (M.map φ).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hVf : IsUnit (V.map φ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hV.map φ.mapMatrix)
  have hUf : IsUnit (U.map φ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hU.map φ.mapMatrix)
  have hE : (M.map φ).rank = ((V.map φ) * (M.map φ) * (U.map φ)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUf,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hVf]
  have h1 : (V * M * U).map φ =
      ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) F) 0 0
        (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) F)).submatrix
          e e).map φ := by rw [h]
  simp only [Matrix.map_mul, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)] at h1
  rw [hE, h1, Matrix.rank_submatrix, brd_rank_fromBlocks_one_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalBlocks
open CFSG
open Matrix

end CFSG.StandardType.ClassicalBlocks
