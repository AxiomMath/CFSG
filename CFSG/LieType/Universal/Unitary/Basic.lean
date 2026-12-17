module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.LieType.Universal.Unitary

open Matrix

variable {F : Type*} [Field F]

@[expose] def antidiag (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

variable (σ : F ≃+* F)

@[expose] def conjTr {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  (A.map σ)ᵀ

theorem conjTr_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    conjTr σ (A * B) = conjTr σ B * conjTr σ A := by
  simp only [conjTr, Matrix.map_mul, transpose_mul]

theorem conjTr_one {n : ℕ} : conjTr σ (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  simp [conjTr]

@[expose] def SU (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) F).det = 1 ∧
    conjTr σ (A : Matrix (Fin n) (Fin n) F) * antidiag n * (A : Matrix (Fin n) (Fin n) F) =
      antidiag n}
  mul_mem' {A B} hA hB := by
    refine ⟨by rw [Units.val_mul, det_mul, hA.1, hB.1, one_mul], ?_⟩
    have e : conjTr σ ((A : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) *
        antidiag n * ((A : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) =
        conjTr σ (B : Matrix (Fin n) (Fin n) F) *
          (conjTr σ (A : Matrix (Fin n) (Fin n) F) * antidiag n * (A : Matrix (Fin n) (Fin n) F)) *
            (B : Matrix (Fin n) (Fin n) F) := by
      rw [conjTr_mul]
      simp only [Matrix.mul_assoc]
    rw [Units.val_mul, e, hA.2, hB.2]
  one_mem' := ⟨by simp, by simp [conjTr_one]⟩
  inv_mem' {A} hA := by
    have hAB : (A : Matrix (Fin n) (Fin n) F) * ((A⁻¹ : GL (Fin n) F) : Matrix _ _ F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_⟩
    · have := congrArg Matrix.det hAB
      rw [det_mul, det_one, hA.1, one_mul] at this
      exact this
    · have key : conjTr σ ((A⁻¹ : GL (Fin n) F) : Matrix _ _ F) *
          (conjTr σ (A : Matrix (Fin n) (Fin n) F) * antidiag n * (A : Matrix _ _ F)) *
            ((A⁻¹ : GL (Fin n) F) : Matrix _ _ F) =
          conjTr σ ((A : Matrix _ _ F) * ((A⁻¹ : GL (Fin n) F) : Matrix _ _ F)) * antidiag n *
            ((A : Matrix _ _ F) * ((A⁻¹ : GL (Fin n) F) : Matrix _ _ F)) := by
        rw [conjTr_mul]
        simp only [Matrix.mul_assoc]
      rw [hA.2, hAB, conjTr_one, Matrix.one_mul, Matrix.mul_one] at key
      exact key

variable {σ}

theorem mem_SU {n : ℕ} {A : GL (Fin n) F} :
    A ∈ SU σ n ↔ (A : Matrix (Fin n) (Fin n) F).det = 1 ∧
      conjTr σ (A : Matrix (Fin n) (Fin n) F) * antidiag n * (A : Matrix (Fin n) (Fin n) F) =
        antidiag n :=
  Iff.rfl

variable (σ)

theorem antidiag_mul_single {n : ℕ} (i j : Fin n) (c : F) :
    antidiag n * single i j c = single (Fin.rev i) j c := by
  ext a b
  simp only [antidiag, Matrix.mul_apply, single_apply]
  rw [Finset.sum_eq_single i]
  · by_cases ha : a = Fin.rev i
    · subst ha; simp
    · have : ¬ Fin.rev i = a := fun h => ha h.symm
      have h2 : i ≠ Fin.rev a := fun h => ha (by rw [h, Fin.rev_rev])
      simp [this, h2]
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

theorem single_mul_antidiag {n : ℕ} (i j : Fin n) (c : F) :
    single i j c * antidiag n = single i (Fin.rev j) c := by
  ext a b
  simp only [antidiag, Matrix.mul_apply, single_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hb : b = Fin.rev j
    · subst hb; simp
    · have : ¬ Fin.rev j = b := fun h => hb h.symm
      simp [hb, this]
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

theorem conjTr_single {n : ℕ} (i j : Fin n) (c : F) :
    conjTr σ (single i j c) = single j i (σ c) := by
  ext a b
  simp only [conjTr, transpose_apply, map_apply, single_apply]
  by_cases h : j = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (i = b ∧ j = a) := fun h'' => h ⟨h''.2, h''.1⟩
    simp [h, h']

theorem conjTr_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    conjTr σ (A + B) = conjTr σ A + conjTr σ B := by
  ext a b; simp [conjTr]

theorem conjTr_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    conjTr σ (A - B) = conjTr σ A - conjTr σ B := by
  ext a b; simp [conjTr]

@[expose] def rootMatrix {n : ℕ} (i j : Fin n) (c : F) : Matrix (Fin n) (Fin n) F :=
  1 + single i j c - single (Fin.rev j) (Fin.rev i) (σ c)

@[expose] def longRootMatrix {n : ℕ} (i : Fin n) (c : F) : Matrix (Fin n) (Fin n) F :=
  1 + single i (Fin.rev i) c

@[expose] def heisenbergMatrix {n : ℕ} (i k : Fin n) (a b : F) : Matrix (Fin n) (Fin n) F :=
  1 + single i k a - single k (Fin.rev i) (σ a) + single i (Fin.rev i) b

variable (hσ : ∀ c, σ (σ c) = c)
include hσ

theorem conjTr_rootMatrix {n : ℕ} (i j : Fin n) (c : F) :
    conjTr σ (rootMatrix σ i j c) = 1 + single j i (σ c) - single (Fin.rev i) (Fin.rev j) c := by
  rw [rootMatrix, conjTr_sub, conjTr_add, conjTr_one, conjTr_single, conjTr_single, hσ]

theorem rootMatrix_isometry {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : i ≠ Fin.rev i)
    (hj : j ≠ Fin.rev j) (c : F) :
    conjTr σ (rootMatrix σ i j c) * antidiag n * rootMatrix σ i j c = antidiag n := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  have h2 : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
  have h3 : j ≠ i := fun h => hij h.symm
  rw [conjTr_rootMatrix σ hσ i j c, rootMatrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, antidiag_mul_single, single_mul_antidiag, Fin.rev_rev,
    single_mul_single_of_ne _ _ _ _ h1, single_mul_single_of_ne _ _ _ _ h2,
    single_mul_single_of_ne _ _ _ _ h3, single_mul_single_of_ne _ _ _ _ hj]
  abel

omit hσ in
theorem conjTr_longRootMatrix {n : ℕ} (i : Fin n) (c : F) :
    conjTr σ (longRootMatrix i c) = 1 + single (Fin.rev i) i (σ c) := by
  rw [longRootMatrix, conjTr_add, conjTr_one, conjTr_single]

omit hσ in
theorem longRootMatrix_isometry {n : ℕ} {i : Fin n} (hi : i ≠ Fin.rev i) {c : F}
    (hc : c + σ c = 0) :
    conjTr σ (longRootMatrix i c) * antidiag n * longRootMatrix i c = antidiag n := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  rw [conjTr_longRootMatrix σ, longRootMatrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    antidiag_mul_single, single_mul_antidiag, single_mul_single_of_ne _ _ _ _ h1]
  calc _ = antidiag n + (single (Fin.rev i) (Fin.rev i) (σ c) +
        single (Fin.rev i) (Fin.rev i) c) := by abel
    _ = antidiag n := by
      rw [← Matrix.single_add, add_comm (σ c), hc, Matrix.single_zero, add_zero]

theorem conjTr_heisenbergMatrix {n : ℕ} (i k : Fin n) (a b : F) :
    conjTr σ (heisenbergMatrix σ i k a b) =
      1 + single k i (σ a) - single (Fin.rev i) k a + single (Fin.rev i) i (σ b) := by
  rw [heisenbergMatrix, conjTr_add, conjTr_sub, conjTr_add, conjTr_one, conjTr_single,
    conjTr_single, conjTr_single, hσ]

theorem heisenbergMatrix_isometry {n : ℕ} {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k)
    (hk : Fin.rev k = k) {a b : F} (hab : b + σ b + σ a * a = 0) :
    conjTr σ (heisenbergMatrix σ i k a b) * antidiag n * heisenbergMatrix σ i k a b =
      antidiag n := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  have h2 : k ≠ i := fun h => hik h.symm
  have h3 : Fin.rev i ≠ k := fun h => hik (by rw [← Fin.rev_rev i, h, hk])
  rw [conjTr_heisenbergMatrix σ hσ, heisenbergMatrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, antidiag_mul_single, single_mul_antidiag, hk,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, single_mul_single_of_ne _ _ _ _ h3]
  have hz : single (Fin.rev i) (Fin.rev i) (σ b) + single (Fin.rev i) (Fin.rev i) (a * σ a) +
      single (Fin.rev i) (Fin.rev i) b = (0 : Matrix (Fin n) (Fin n) F) := by
    rw [← Matrix.single_add, ← Matrix.single_add]
    have : σ b + a * σ a + b = 0 := by
      calc σ b + a * σ a + b = b + σ b + σ a * a := by ring
        _ = 0 := hab
    rw [this, Matrix.single_zero]
  calc _ = antidiag n + (single (Fin.rev i) (Fin.rev i) (σ b) +
        single (Fin.rev i) (Fin.rev i) (a * σ a) + single (Fin.rev i) (Fin.rev i) b) := by abel
    _ = antidiag n := by rw [hz, add_zero]

omit hσ

theorem rootMatrix_eq_mul {n : ℕ} {i j : Fin n} (hj : j ≠ Fin.rev j) (c : F) :
    rootMatrix σ i j c =
      transvection i j c * transvection (Fin.rev j) (Fin.rev i) (-σ c) := by
  rw [rootMatrix, transvection, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, single_mul_single_of_ne _ _ _ _ hj,
    add_zero, ← single_neg]
  abel

theorem det_rootMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hj : j ≠ Fin.rev j) (c : F) :
    (rootMatrix σ i j c).det = 1 := by
  have h' : Fin.rev j ≠ Fin.rev i := fun h => hij (Fin.rev_injective h).symm
  rw [rootMatrix_eq_mul σ hj, det_mul, det_transvection_of_ne _ _ hij,
    det_transvection_of_ne _ _ h', one_mul]

theorem det_longRootMatrix {n : ℕ} {i : Fin n} (hi : i ≠ Fin.rev i) (c : F) :
    (longRootMatrix i c).det = 1 := by
  rw [longRootMatrix, ← transvection, det_transvection_of_ne _ _ hi]

theorem heisenbergMatrix_eq_mul {n : ℕ} {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k)
    (a b : F) :
    heisenbergMatrix σ i k a b = transvection i k a * transvection k (Fin.rev i) (-σ a) *
      transvection i (Fin.rev i) (b + a * σ a) := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  have h2 : k ≠ i := fun h => hik h.symm
  rw [heisenbergMatrix, transvection, transvection, transvection]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, add_zero]
  rw [mul_neg, ← single_neg, ← single_neg]
  have : single i (Fin.rev i) (b + a * σ a) = single i (Fin.rev i) b +
      single i (Fin.rev i) (a * σ a) := Matrix.single_add _ _ _ _
  rw [this]
  abel

theorem det_heisenbergMatrix {n : ℕ} {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k)
    (hk : Fin.rev k = k) (a b : F) :
    (heisenbergMatrix σ i k a b).det = 1 := by
  have h3 : k ≠ Fin.rev i := fun h => hik (by rw [← Fin.rev_rev i, ← h, hk])
  rw [heisenbergMatrix_eq_mul σ hi hik, det_mul, det_mul, det_transvection_of_ne _ _ hik,
    det_transvection_of_ne _ _ h3, det_transvection_of_ne _ _ hi, one_mul, one_mul]

theorem rootMatrix_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : i ≠ Fin.rev i)
    (hj : j ≠ Fin.rev j) (c d : F) :
    rootMatrix σ i j c * rootMatrix σ i j d = rootMatrix σ i j (c + d) := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  have h2 : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
  have h3 : j ≠ i := fun h => hij h.symm
  rw [rootMatrix, rootMatrix, rootMatrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_of_ne _ _ _ _ h1, single_mul_single_of_ne _ _ _ _ h2,
    single_mul_single_of_ne _ _ _ _ h3, single_mul_single_of_ne _ _ _ _ hj, map_add,
    Matrix.single_add]
  abel

theorem rootMatrix_zero {n : ℕ} (i j : Fin n) : rootMatrix σ i j 0 = 1 := by
  simp [rootMatrix]

theorem longRootMatrix_mul {n : ℕ} {i : Fin n} (hi : i ≠ Fin.rev i) (c d : F) :
    longRootMatrix i c * longRootMatrix i d = longRootMatrix i (c + d) := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  rw [longRootMatrix, longRootMatrix, longRootMatrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_of_ne _ _ _ _ h1, Matrix.single_add]
  abel

theorem longRootMatrix_zero {n : ℕ} (i : Fin n) : longRootMatrix (F := F) i 0 = 1 := by
  simp [longRootMatrix]

theorem heisenbergMatrix_mul {n : ℕ} {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k)
    (hk : Fin.rev k = k) (a b a' b' : F) :
    heisenbergMatrix σ i k a b * heisenbergMatrix σ i k a' b' =
      heisenbergMatrix σ i k (a + a') (b + b' - a * σ a') := by
  have h1 : Fin.rev i ≠ i := fun h => hi h.symm
  have h2 : k ≠ i := fun h => hik h.symm
  have h3 : Fin.rev i ≠ k := fun h => hik (by rw [← Fin.rev_rev i, h, hk])
  rw [heisenbergMatrix, heisenbergMatrix, heisenbergMatrix, sub_eq_add_neg (b + b') (a * σ a'),
    Matrix.single_add, Matrix.single_add, ← single_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, single_mul_single_of_ne _ _ _ _ h3, map_add,
    Matrix.single_add]
  abel

theorem heisenbergMatrix_zero {n : ℕ} (i k : Fin n) : heisenbergMatrix σ i k 0 0 = 1 := by
  simp [heisenbergMatrix]

@[expose] def traceZero : AddSubgroup F where
  carrier := {c | c + σ c = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    calc a + b + (σ a + σ b) = (a + σ a) + (b + σ b) := by ring
      _ = 0 := by rw [ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    rw [← neg_add, ha, neg_zero]

theorem mem_traceZero {c : F} : c ∈ traceZero σ ↔ c + σ c = 0 := Iff.rfl

include hσ

@[expose] noncomputable def rootHom {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : i ≠ Fin.rev i)
    (hj : j ≠ Fin.rev j) : Multiplicative F →* SU σ n where
  toFun c := ⟨⟨rootMatrix σ i j c.toAdd, rootMatrix σ i j (-c.toAdd),
      by rw [rootMatrix_mul σ hij hi hj, add_neg_cancel, rootMatrix_zero],
      by rw [rootMatrix_mul σ hij hi hj, neg_add_cancel, rootMatrix_zero]⟩,
    det_rootMatrix σ hij hj _, rootMatrix_isometry σ hσ hij hi hj _⟩
  map_one' := Subtype.ext (Units.ext (rootMatrix_zero σ i j))
  map_mul' c d := Subtype.ext (Units.ext (by
    change rootMatrix σ i j (c.toAdd + d.toAdd) =
      rootMatrix σ i j c.toAdd * rootMatrix σ i j d.toAdd
    rw [rootMatrix_mul σ hij hi hj]))

theorem coe_rootHom {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : i ≠ Fin.rev i)
    (hj : j ≠ Fin.rev j) (c : Multiplicative F) :
    ((rootHom σ hσ hij hi hj c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      rootMatrix σ i j c.toAdd :=
  rfl

omit hσ in
@[expose] noncomputable def longRootHom {n : ℕ} {i : Fin n} (hi : i ≠ Fin.rev i) :
    Multiplicative (traceZero σ) →* SU σ n where
  toFun c := ⟨⟨longRootMatrix i (c.toAdd : F), longRootMatrix i (-(c.toAdd : F)),
      by rw [longRootMatrix_mul hi, add_neg_cancel, longRootMatrix_zero],
      by rw [longRootMatrix_mul hi, neg_add_cancel, longRootMatrix_zero]⟩,
    det_longRootMatrix hi _, longRootMatrix_isometry σ hi c.toAdd.2⟩
  map_one' := Subtype.ext (Units.ext (longRootMatrix_zero i))
  map_mul' c d := Subtype.ext (Units.ext (by
    change longRootMatrix i ((c.toAdd : F) + d.toAdd) =
      longRootMatrix i (c.toAdd : F) * longRootMatrix i (d.toAdd : F)
    rw [longRootMatrix_mul hi]))

omit hσ in
theorem coe_longRootHom {n : ℕ} {i : Fin n} (hi : i ≠ Fin.rev i)
    (c : Multiplicative (traceZero σ)) :
    ((longRootHom σ hi c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      longRootMatrix i (c.toAdd : F) :=
  rfl

@[expose] noncomputable def heisenbergSubgroup {n : ℕ} {i k : Fin n} (hi : i ≠ Fin.rev i)
    (hik : i ≠ k) (hk : Fin.rev k = k) : Subgroup (SU σ n) where
  carrier := {g | ∃ a b : F, b + σ b + σ a * a = 0 ∧
    ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = heisenbergMatrix σ i k a b}
  mul_mem' := by
    rintro g g' ⟨a, b, hab, hg⟩ ⟨a', b', hab', hg'⟩
    refine ⟨a + a', b + b' - a * σ a', ?_, ?_⟩
    · rw [map_sub, map_add, map_add, map_mul, hσ]
      calc b + b' - a * σ a' + (σ b + σ b' - σ a * a') + (σ a + σ a') * (a + a')
          = (b + σ b + σ a * a) + (b' + σ b' + σ a' * a') := by ring
        _ = 0 := by rw [hab, hab', add_zero]
    · change ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * ((g' : GL (Fin n) F) : Matrix _ _ F)
        = _
      rw [hg, hg', heisenbergMatrix_mul σ hi hik hk]
  one_mem' := ⟨0, 0, by simp, by rw [heisenbergMatrix_zero]; rfl⟩
  inv_mem' := by
    rintro g ⟨a, b, hab, hg⟩
    refine ⟨-a, -b - a * σ a, ?_, ?_⟩
    · rw [map_sub, map_neg, map_neg, map_mul, hσ]
      calc -b - a * σ a + (-σ b - σ a * a) + -σ a * -a = -(b + σ b + σ a * a) := by ring
        _ = 0 := by rw [hab, neg_zero]
    · have hmul : heisenbergMatrix σ i k a b * heisenbergMatrix σ i k (-a) (-b - a * σ a) = 1 := by
        rw [heisenbergMatrix_mul σ hi hik hk, map_neg]
        have h1 : a + -a = 0 := add_neg_cancel a
        have h2 : b + (-b - a * σ a) - a * -σ a = 0 := by ring
        rw [h1, h2, heisenbergMatrix_zero]
      have hinv : ((g⁻¹ : SU σ n) : GL (Fin n) F) = (g : GL (Fin n) F)⁻¹ := rfl
      rw [hinv, Matrix.coe_units_inv, hg]
      exact Matrix.inv_eq_right_inv hmul

end CFSG.LieType.Universal.Unitary

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Matrix
open CFSG.LieType.Universal.Unitary
variable {ℓ : ℕ} {n : ℕ} {K : Type} [Field K]

public theorem longRootHom_pow_ringChar [CharP K ℓ] {σ : K ≃+* K} {i : Fin n} (hi : i ≠ Fin.rev i)
    (c : Multiplicative (traceZero σ)) : longRootHom σ hi c ^ ringChar K = 1 := by
  rw [← map_pow]
  have : c ^ ringChar K = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, nsmul_eq_mul, ringChar.Nat.cast_ringChar,
      zero_mul]
  rw [this, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Matrix
open CFSG.LieType.Universal.Unitary
variable {ℓ : ℕ} {n : ℕ} {K : Type} [Field K]

public theorem rootHom_pow_ringChar [CharP K ℓ] {σ : K ≃+* K} (hσ : ∀ c, σ (σ c) = c) {i j : Fin n}
    (hij : i ≠ j) (hi : i ≠ Fin.rev i) (hj : j ≠ Fin.rev j) (c : Multiplicative K) :
    rootHom σ hσ hij hi hj c ^ ringChar K = 1 := by
  rw [← map_pow]
  have : c ^ ringChar K = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]
  rw [this, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open Matrix
open CFSG.LieType.Universal.Unitary
variable {F : Type*} [Field F] (σ : F ≃+* F) {n : ℕ}

public theorem heisenbergMatrix_pow {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k) (hk : Fin.rev k = k)
    (a b : F) (m : ℕ) :
    heisenbergMatrix σ i k a b ^ m =
      heisenbergMatrix σ i k ((m : F) * a) ((m : F) * b - (m.choose 2 : F) * (a * σ a)) := by
  induction m with
  | zero => simp [heisenbergMatrix_zero]
  | succ m ih =>
    rw [pow_succ, ih, heisenbergMatrix_mul σ hi hik hk, Nat.choose_succ_succ', Nat.choose_one_right]
    congr 1
    · push_cast
      ring
    · push_cast
      ring

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.LieType.Universal.Unitary
open Matrix
variable {F : Type*} [Field F] (σ : F ≃+* F) {n : ℕ}

public theorem conjTr_apply (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    conjTr σ A i j = σ (A j i) := by
  simp [conjTr]

end CFSG.LieType.Universal.Unitary

namespace CFSG.ComponentClassification.RankTwoOddLie
open scoped MatrixGroups commutatorElement

public theorem sl2Three_centralizer_Q_aux :
    ∀ x : SL(2, ZMod 3), (∀ y : SL(2, ZMod 3), y ^ 4 = 1 → x * y = y * x) → x = 1 ∨ x = -1 := by
  decide +kernel

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG.RankThree.PartOne.StrongP
open Matrix
open CFSG.LieType.Universal.Unitary
open scoped MatrixGroups
variable {F : Type} [Field F] (σ : F ≃+* F)

public theorem heisenbergMatrix_entry3 (a b : F) :
    heisenbergMatrix σ (0 : Fin 3) 1 a b 0 2 = b := by
  have e0 : Fin.rev (0 : Fin 3) = 2 := rfl
  simp [heisenbergMatrix, e0]

end CFSG.RankThree.PartOne.StrongP

namespace CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups
variable {F : Type} [Field F]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.CGT.PushingUpLit.A78
open Matrix
open CFSG.LieType.Universal.Unitary

public theorem antidiag_four {F : Type} [Field F] : (antidiag 4 : Matrix (Fin 4) (Fin 4) F) =
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antidiag, Fin.rev]

end CFSG.CGT.PushingUpLit.A78

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.LieType.Universal.Unitary
open Matrix
variable {F : Type} [Field F]

public theorem qd_conjTr_conjTr {n : ℕ} (σ : F ≃+* F) (hσ : ∀ c, σ (σ c) = c)
    (A : Matrix (Fin n) (Fin n) F) : conjTr σ (conjTr σ A) = A := by
  ext i j
  simp [conjTr, hσ]

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG

public theorem commute_of_le_one {E : Type*} [Field E] {m : ℕ} (hm : m ≤ 1)
    (g g' : GL (Fin m) E) : g * g' = g' * g := by
  apply Units.ext
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, Subsingleton.elim j i, mul_comm]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec4
open Matrix
open CFSG.LieType.Universal.Unitary
variable {K : Type} [Field K] {σ : K ≃+* K}

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.k328r6g_conjTr_diagonal {n : ℕ} (d : Fin n → K) :
    conjTr σ (diagonal d) = diagonal fun i => σ (d i) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [conjTr]
  · simp [conjTr, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal

public lemma bmSDU_antidiag_herm {F : Type} [Field F] (σ : F →+* F) (n : ℕ) :
    Matrix.transpose ((Unitary.antidiag n).map σ) = Unitary.antidiag n := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.map_apply]
  have hanti : ∀ (a b : Fin n), (Unitary.antidiag n : Matrix (Fin n) (Fin n) F) a b =
      if b = a.rev then 1 else 0 := fun a b => rfl
  rw [hanti j i, hanti i j]
  by_cases h : i = j.rev
  · have h2 : j = i.rev := by rw [h, Fin.rev_rev]
    rw [ite_eq_left h, ite_eq_left h2, map_one]
  · have h2 : j ≠ i.rev := by intro h2; apply h; rw [h2, Fin.rev_rev]
    rw [ite_eq_right h, ite_eq_right h2, map_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal

public lemma bmDPU_anti_symm {F : Type} [Field F] (r : ℕ) :
    Matrix.transpose (Unitary.antidiag r : Matrix (Fin r) (Fin r) F) = Unitary.antidiag r := by
  ext i j
  simp only [Matrix.transpose_apply, Unitary.antidiag, Matrix.of_apply]
  by_cases h : i = Fin.rev j
  · have h' : j = Fin.rev i := by rw [h, Fin.rev_rev]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : j ≠ Fin.rev i := fun hh => h (by rw [hh, Fin.rev_rev])
    rw [ite_eq_right h, ite_eq_right h']

end CFSG.StandardType.ClassicalPosition

namespace CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.ChevGen
open Matrix
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
public theorem _root_.CFSG.QuasithinUnique.Setup.Family.antidiag_three' : (antidiag 3 : Matrix (Fin 3) (Fin 3) F) = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antidiag]

end CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.ChevGen

namespace CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F]

public theorem heisenbergMatrix_apply_i_rev {σ : F ≃+* F} {n : ℕ}
    {i k : Fin n} (hi : i ≠ Fin.rev i) (hik : i ≠ k) (hk : Fin.rev k = k) (a b : F) :
    heisenbergMatrix σ i k a b i (Fin.rev i) = b := by
  have hki : k ≠ Fin.rev i := fun h => hik (by rw [← Fin.rev_rev i, ← h, hk])
  simp [heisenbergMatrix, hi, hik.symm, hki]

end CFSG.LieType.Universal.Unitary

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary

public theorem gPSUr_map_conj_subtype {F : Type} [Field F] {n : ℕ} (σ : F ≃+* F)
    (u : Unitary.SU σ n) (H : Subgroup (Unitary.SU σ n)) :
    (H.map (MulAut.conj u).toMonoidHom).map (Unitary.SU σ n).subtype =
      (H.map (Unitary.SU σ n).subtype).map
        (MulAut.conj ((u : GL (Fin n) F)) : MulAut (GL (Fin n) F)).toMonoidHom := by
  apply le_antisymm
  · rintro g ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    refine Subgroup.mem_map.2 ⟨(x : GL (Fin n) F),
      Subgroup.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    change MulAut.conj ((u : GL (Fin n) F)) ((x : GL (Fin n) F)) =
      (Unitary.SU σ n).subtype ((MulAut.conj u) x)
    simp [MulAut.conj_apply]
  · rintro g ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    refine Subgroup.mem_map.2 ⟨(MulAut.conj u) x, ?_, ?_⟩
    · exact Subgroup.mem_map.2 ⟨x, hx, rfl⟩
    · change (Unitary.SU σ n).subtype ((MulAut.conj u) x) =
        MulAut.conj ((u : GL (Fin n) F)) ((x : GL (Fin n) F))
      simp [MulAut.conj_apply]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.TypeA
open Matrix
variable {d : ℕ} {K : Type} [Field K]

public theorem commute_scalar_GL (s : Kˣ) (A : GL (Fin d) K) :
    Commute (Matrix.GeneralLinearGroup.scalar (Fin d) s) A :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
    exact Matrix.scalar_commute (s : K) (fun _ => Commute.all _ _) _)

end CFSG.StandardType.TypeA

namespace CFSG.StandardType.InnerDiagSU
open Matrix
open CFSG.LieType.Universal.Unitary

public theorem suTwo_two_scalar {F : Type} [Field F] {M : Matrix (Fin 2) (Fin 2) F}
    (h1 : M * longRootMatrix (0 : Fin 2) (1 : F) = longRootMatrix 0 1 * M)
    (h2 : M * longRootMatrix (1 : Fin 2) (1 : F) = longRootMatrix 1 1 * M) :
    ∃ c : F, M = Matrix.scalar (Fin 2) c := by
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h1 0) 1
  have e3 := congrFun (congrFun h2 0) 0
  simp [longRootMatrix, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have h10 : M 1 0 = 0 := e1
  have h01 : M 0 1 = 0 := e3
  have h11 : M 1 1 = M 0 0 := by
    have h := e2
    rw [e3, zero_add, add_zero] at h
    exact h.symm
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h10, h01, h11]

end CFSG.StandardType.InnerDiagSU

namespace CFSG.StandardType.GGOppRadSpU
open Matrix
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F]

public theorem antidiag_mulVec_apply {n : ℕ} (v : Fin n → F) (i : Fin n) :
    (antidiag n *ᵥ v) i = v (Fin.rev i) := by
  simp [antidiag, mulVec, dotProduct]

end CFSG.StandardType.GGOppRadSpU

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal

public lemma bmSDU_anti_map {F : Type} [Field F] (σ : F →+* F) (r : ℕ) :
    (Unitary.antidiag r : Matrix (Fin r) (Fin r) F).map σ = Unitary.antidiag r := by
  ext i j
  rw [Matrix.map_apply]
  have hanti : ∀ a b : Fin r, (Unitary.antidiag r : Matrix (Fin r) (Fin r) F) a b =
      if b = a.rev then 1 else 0 := fun a b => rfl
  rw [hanti i j]
  by_cases h : j = i.rev
  · rw [ite_eq_left h, map_one]
  · rw [ite_eq_right h, map_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.RankThree.PartOne.CTP
open Matrix
open CFSG.LieType.Universal.Unitary
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem _root_.CFSG.HardMathSupport.U4FF.J_mul_J : (antidiag 4 : Matrix (Fin 4) (Fin 4) K) * antidiag 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antidiag, Matrix.mul_apply, Fin.sum_univ_four, Fin.rev]

end CFSG.RankThree.PartOne.CTP

namespace CFSG.ClassicalInvolution.ModelFacts
open Matrix
open CFSG.LieType.Universal.Unitary
open scoped MatrixGroups
variable {F : Type} [Field F] (σ : F ≃+* F) {n : ℕ}

public theorem conjTr_smul_eq (c : F) (A : Matrix (Fin n) (Fin n) F) :
    conjTr σ (c • A) = σ c • conjTr σ A := by
  ext i j
  simp [conjTr]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.QuasithinUnique.Setup.Family
open Matrix
variable {K : Type} [Field K] (σ : K ≃+* K)

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155R1.res1U3_map_mul (M N : Matrix (Fin 3) (Fin 3) K) :
    (M * N).map σ = M.map σ * N.map σ :=
  (σ.toRingHom.mapMatrix).map_mul M N

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.StandardType.RCKRP
open CFSG.LieType.Universal
open scoped Matrix

public lemma rckRPht_conjTr_map {F L : Type*} [Field F] [Field L]
    {σF : F ≃+* F} {σL : L ≃+* L} (τ : F ≃+* L)
    (hτ : ∀ c, τ (σF c) = σL (τ c)) {m : ℕ} (M : Matrix (Fin m) (Fin m) F) :
    Unitary.conjTr σL (M.map τ) = (Unitary.conjTr σF M).map τ := by
  ext i j
  simp only [Unitary.conjTr, Matrix.transpose_apply, Matrix.map_apply]
  exact (hτ (M j i)).symm

end CFSG.StandardType.RCKRP

namespace CFSG.ClassicalInvolution.ModelFacts.Orth15.InnerSu
open Matrix
open CFSG.LieType.Universal.Unitary
open scoped MatrixGroups
variable {K : Type} [Field K] {σ : K ≃+* K}

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.conjTr_conjTr_of_invol (hσσ : ∀ c, σ (σ c) = c) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    conjTr σ (conjTr σ M) = M := by
  ext i j
  simp [conjTr, hσσ]

end CFSG.ClassicalInvolution.ModelFacts.Orth15.InnerSu

namespace CFSG.LieType.Universal.Unitary
open Matrix
variable {F : Type*} [Field F] (σ : F ≃+* F) {n : ℕ}

public theorem _root_.CFSG.StandardType.QTwo.qTwoFrontQ_invol_conjTr_smul (c : F) (A : Matrix (Fin n) (Fin n) F) :
    conjTr σ (c • A) = σ c • conjTr σ A := by
  ext i j
  simp [conjTr]

end CFSG.LieType.Universal.Unitary

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.LieType.Universal.Unitary
open Matrix
variable {F : Type} [Field F]

public theorem qd_conjTr_smul {n : ℕ} (σ : F ≃+* F) (c : F) (A : Matrix (Fin n) (Fin n) F) :
    conjTr σ (c • A) = σ c • conjTr σ A := by
  ext i j
  simp [conjTr]

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.StandardType.GGL45TA
variable {d : ℕ} {k : Type} [Field k]

public theorem _root_.CFSG.scalarGL_mul_coe (c : kˣ) (x : GL (Fin d) k) :
    ((Matrix.GeneralLinearGroup.scalar (Fin d) c * x : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) =
      (c : k) • (x : Matrix (Fin d) (Fin d) k) := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.smul_eq_diagonal_mul]

end CFSG.StandardType.GGL45TA

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open Matrix
variable {n : ℕ} {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem _root_.CFSG.scalar_injective_fin (hn : 0 < n) :
    Function.Injective (GeneralLinearGroup.scalar (Fin n) : Fˣ →* GL (Fin n) F) := by
  intro c d h
  have := congrArg (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F) ⟨0, hn⟩ ⟨0, hn⟩) h
  simp only [GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_apply_eq] at this
  exact Units.ext this

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG

public theorem mul_comm_GL_of_le_one {M : Type} [Field M] {a : ℕ} (ha : a ≤ 1) (x y : GL (Fin a) M) :
    x * y = y * x := by
  interval_cases a
  · exact Units.ext (Subsingleton.elim _ _)
  · apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]

end CFSG

namespace CFSG
open Matrix
variable {K : Type} [Field K]

public theorem mul_inv_mulVec (A : GL (Fin 3) K) (w : Fin 3 → K) :
    (A : Matrix (Fin 3) (Fin 3) K) *ᵥ (((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ w) =
      w := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec4.RonanK423
open Matrix
open CFSG
open CFSG.LieType.Universal.Unitary (SU mem_SU conjTr antidiag)
variable {F : Type} [Field F] [Finite F] [CharP F 2] (σ : F ≃+* F)

omit [Finite F] [CharP F 2] in
public theorem conjTr_diagonal_eq (d : Fin 4 → F) :
    conjTr σ (diagonal d) = diagonal (fun i => σ (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [conjTr]
  · simp [conjTr, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

end CFSG.RankThree.PartTwo.Sec4.RonanK423

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.StandardType

public lemma bmDPU_anti_vecMul {F : Type} [Field F] {r : ℕ} (v : Fin r → F) :
    Matrix.vecMul v (Unitary.antidiag r) =
      Matrix.mulVec (Unitary.antidiag r : Matrix (Fin r) (Fin r) F) v := by
  ext j
  simp only [Matrix.vecMul_apply, Matrix.mulVec_apply, dotProduct, Matrix.col_apply,
    Matrix.row_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsymm : (Unitary.antidiag r : Matrix (Fin r) (Fin r) F) i j =
      (Unitary.antidiag r : Matrix (Fin r) (Fin r) F) j i := by
    have h := congrFun (congrFun (bmDPU_anti_symm (F := F) r) j) i
    simpa [Matrix.transpose_apply] using h
  rw [hsymm, mul_comm]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.RankThree.PartTwo.KFacts.OutFixCentralThree
open Matrix
variable {K : Type} [Field K]

public theorem conj_scalar_eq {n : ℕ} (A : GL (Fin n) K) (a : K) :
    (A : Matrix (Fin n) (Fin n) K) * scalar (Fin n) a *
      ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = scalar (Fin n) a := by
  rw [← (Matrix.scalar_commute a (fun r => Commute.all a r) _).eq, Matrix.mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

end CFSG.RankThree.PartTwo.KFacts.OutFixCentralThree

namespace CFSG.LieType.SpinGeom
open scoped Matrix
variable {K : Type} [Field K] [CharP K 2]

public theorem transvection_mul_self (i j : Fin 3) (hij : i ≠ j) (r : K) :
    Matrix.transvection i j r * Matrix.transvection i j r = 1 := by
  rw [Matrix.transvection_mul_transvection_same i j hij, CharTwo.add_self_eq_zero,
    Matrix.transvection_zero]

end CFSG.LieType.SpinGeom

namespace CFSG.LieType.SeitzGeneration.SUPair
open Matrix
open CFSG.LieType.Universal.Unitary
variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ}

public theorem conjTr_conjTr (hσ : ∀ c, σ (σ c) = c) (M : Matrix (Fin n) (Fin n) K) :
    conjTr σ (conjTr σ M) = M := by
  ext i j
  simp [conjTr, hσ]

end CFSG.LieType.SeitzGeneration.SUPair

namespace CFSG
open Matrix
variable {n : ℕ} {K : Type} [Field K]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T173A.coe_scalar_eq_smul_one (c : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (c : K) • 1 := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul,
    Matrix.mul_one]

end CFSG

namespace CFSG.StandardType.SUModel
open Matrix
variable {K : Type} [Field K] {n : ℕ}

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.Tables.T1b.det_scalar_gl (c : Kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) c) = c ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Units.val_pow_eq_pow_val]

end CFSG.StandardType.SUModel

namespace CFSG.LocalAnalysis.RankFourTheoremC.TorusU
open Matrix
open CFSG.LieType.Universal.Unitary
variable {K : Type} [Field K] {σ : K ≃+* K} {n : ℕ}

public theorem conjTr_conjTr (hσ : ∀ c, σ (σ c) = c) (A : Matrix (Fin n) (Fin n) K) :
    conjTr σ (conjTr σ A) = A := by
  ext i j
  simp [conjTr, hσ]

end CFSG.LocalAnalysis.RankFourTheoremC.TorusU

namespace CFSG.RankThree.GF2n.Smith81
open Module
variable {K : Type} [Field K]

public theorem finrank_map_mulVecLin (g : GL (Fin 6) K) (W : Submodule K (Fin 6 → K)) :
    finrank K (W.map (Matrix.mulVecLin (g : Matrix (Fin 6) (Fin 6) K))) = finrank K W := by
  have hinj : Function.Injective (Matrix.mulVecLin (g : Matrix (Fin 6) (Fin 6) K)) := by
    intro x y h
    have h' := congrArg (Matrix.mulVec ((g⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h'
  exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput
open Matrix
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F] {n : ℕ}

public theorem mul_antidiag_apply (M : Matrix (Fin n) (Fin n) F) (x y : Fin n) :
    (M * (antidiag n : Matrix (Fin n) (Fin n) F)) x y = M x (Fin.rev y) := by
  simp only [Matrix.mul_apply, antidiag, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.rev y)]
  · simp
  · intro t _ ht
    have : y ≠ Fin.rev t := fun e => ht (by rw [e, Fin.rev_rev])
    simp [this]
  · simp

end CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseA
open Matrix
variable {K : Type*} [Field K]

public theorem det_scalar_eq {n : ℕ} (c : Kˣ) :
    ((GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
      (c : K) ^ n := by
  have e := congrArg Units.val (GeneralLinearGroup.det_scalar (n := Fin n) c)
  rw [Units.val_pow_eq_pow_val, Fintype.card_fin] at e
  exact e

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseA

namespace CFSG.StandardType.GGOppRadSpU
open Matrix
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F] {σ : F ≃+* F}

public theorem conjTr_antidiag (n : ℕ) :
    conjTr σ (antidiag n : Matrix (Fin n) (Fin n) F) = antidiag n := by
  ext a b
  simp only [conjTr, transpose_apply, map_apply, antidiag, of_apply]
  by_cases h : a = Fin.rev b
  · have h' : b = Fin.rev a := by rw [h, Fin.rev_rev]
    rw [ite_eq_left h, ite_eq_left h', map_one]
  · have h' : ¬ b = Fin.rev a := fun h' => h (by rw [h', Fin.rev_rev])
    rw [ite_eq_right h, ite_eq_right h', map_zero]

end CFSG.StandardType.GGOppRadSpU

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.Insp
open Matrix
open CFSG.LieType.Universal.Unitary
variable {K : Type} [Field K] (σ : K ≃+* K)

public theorem conjTr_antidiag (n : ℕ) :
    conjTr σ (antidiag n : Matrix (Fin n) (Fin n) K) = antidiag n := by
  ext i j
  simp only [conjTr, antidiag, transpose_apply, map_apply, of_apply]
  by_cases h : i = Fin.rev j
  · have h' : j = Fin.rev i := by rw [h, Fin.rev_rev]
    rw [ite_eq_left h, ite_eq_left h', map_one]
  · have h' : ¬ j = Fin.rev i := fun hh => h (by rw [hh, Fin.rev_rev])
    rw [ite_eq_right h, ite_eq_right h', map_zero]

end CFSG.LocalAnalysis.UniquenessCase.UCK.Insp

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput
open Matrix
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F] {n : ℕ}

public theorem antidiag_mul_apply (M : Matrix (Fin n) (Fin n) F) (x y : Fin n) :
    ((antidiag n : Matrix (Fin n) (Fin n) F) * M) x y = M (Fin.rev x) y := by
  simp only [Matrix.mul_apply, antidiag, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.rev x)]
  · simp
  · intro t _ ht
    have : t ≠ Fin.rev x := ht
    simp [this]
  · simp

end CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput

namespace CFSG.LocalAnalysis.GLTheoremA.KD1426Lie
open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

public theorem conj_scalar_eq (g : GL (Fin 3) K) (ξ : Kˣ) :
    g * GeneralLinearGroup.scalar (Fin 3) ξ * g⁻¹ = GeneralLinearGroup.scalar (Fin 3) ξ := by
  rw [mul_assoc, GeneralLinearGroup.scalar_commute, ← mul_assoc, mul_inv_cancel, one_mul]

end CFSG.LocalAnalysis.GLTheoremA.KD1426Lie

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp.CompsPTwoDPair
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
open scoped Matrix MatrixGroups
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {K : Type} [Field K]

public theorem su_det (σ : K ≃+* K) (g : SU σ 4) :
    ((g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K).det = 1 :=
  (mem_SU.1 g.2).1

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp.CompsPTwoDPair

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.Insp
open Matrix
open CFSG.LieType.Universal.Unitary
variable {F : Type} [Field F] (σ : F ≃+* F)

public theorem conjTr_diagonal {n : ℕ} (d : Fin n → F) :
    conjTr σ (diagonal d) = diagonal (fun i => σ (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [conjTr]
  · simp [conjTr, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

end CFSG.LocalAnalysis.UniquenessCase.UCK.Insp

namespace CFSG.RankThree.PartTwo.Census
open Matrix
variable {K : Type} [Field K]

public theorem one_add_mul_one_add [CharP K 2] {n : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : N * N = 0) : (1 + N) * (1 + N) = 1 := by
  have hNN : N + N = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hN, add_zero, add_assoc, hNN,
    add_zero]

end CFSG.RankThree.PartTwo.Census

namespace CFSG.Monster.B.TwoA.Fischer

public theorem sq_eq_one_of_mem_zpowers {G : Type*} [Group G] {g x : G} (hg : g ^ 2 = 1)
    (hx : x ∈ Subgroup.zpowers g) : x ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

end CFSG.Monster.B.TwoA.Fischer

namespace CFSG.GH74.Uniqueness.Bender.Frame
open Matrix
open scoped commutatorElement
variable {E : Type} [Field E]

public theorem scalar_mulVec (c : Eˣ) (x : Fin 3 → E) :
    ((GeneralLinearGroup.scalar (Fin 3) c : GL (Fin 3) E) : Matrix (Fin 3) (Fin 3) E) *ᵥ x =
      (c : E) • x := by
  ext a
  simp [GeneralLinearGroup.coe_scalar, scalar_apply, mulVec_diagonal]

end CFSG.GH74.Uniqueness.Bender.Frame
