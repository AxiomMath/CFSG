module

public import CFSG.LieType.Steinberg.CentralExt.SUThree
public import CFSG.LieType.Universal.Unitary.Clause0
public import CFSG.Assembly.Subnormal

public section

namespace CFSG.ClassicalInvolution.Phan

open Matrix CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits CFSG.LieType.Steinberg

section BlockMat

variable {F : Type*} [Field F] {m k i : ℕ}

@[expose] def blockSel (F : Type*) [Field F] (m k i : ℕ) : Matrix (Fin m) (Fin k) F :=
  Matrix.of fun a j => if a.val = i + j.val then 1 else 0

theorem blockSel_apply (a : Fin m) (j : Fin k) :
    blockSel F m k i a j = if a.val = i + j.val then 1 else 0 :=
  rfl

theorem blockSel_transpose_mul_self (h : i + k ≤ m) :
    (blockSel F m k i)ᵀ * blockSel F m k i = 1 := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hj : i + j.val < m := by have := j.isLt; omega
  rw [Finset.sum_eq_single (⟨i + j.val, hj⟩ : Fin m)]
  · simp only [transpose_apply, blockSel_apply, ite_true, one_mul]
    by_cases hjj : j = j'
    · subst hjj
      simp
    · have : ¬ (i + j.val = i + j'.val) := fun h' => hjj (Fin.ext (by omega))
      simp [hjj, Fin.val_inj]
  · intro a _ ha
    simp only [transpose_apply, blockSel_apply]
    have : ¬ a.val = i + j.val := fun h' => ha (Fin.ext (by simpa using h'))
    simp [this]
  · simp

@[expose] def blockMat (m i : ℕ) {k : ℕ} (A : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin m) (Fin m) F :=
  1 + blockSel F m k i * (A - 1) * (blockSel F m k i)ᵀ

theorem blockMat_mul (h : i + k ≤ m) (A B : Matrix (Fin k) (Fin k) F) :
    blockMat m i (A * B) = blockMat m i A * blockMat m i B := by
  have hL := blockSel_transpose_mul_self (F := F) h
  unfold blockMat
  set L : Matrix (Fin m) (Fin k) F := blockSel F m k i
  have e1 : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
  have e2 : (L * (A - 1) * Lᵀ) * (L * (B - 1) * Lᵀ) = L * ((A - 1) * (B - 1)) * Lᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L (((B - 1) * Lᵀ)), hL, Matrix.one_mul]
  have hG : L * (A * B - 1) * Lᵀ =
      L * (A - 1) * Lᵀ + L * (B - 1) * Lᵀ + L * ((A - 1) * (B - 1)) * Lᵀ := by
    rw [e1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have key : ∀ E E' G : Matrix (Fin m) (Fin m) F, G = E + E' + E * E' →
      1 + G = (1 + E) * (1 + E') := by
    intro E E' G hG
    rw [hG]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  exact key _ _ _ (by rw [hG, e2])

theorem blockMat_one : blockMat m i (1 : Matrix (Fin k) (Fin k) F) = 1 := by
  simp [blockMat]

theorem det_blockMat (h : i + k ≤ m) (A : Matrix (Fin k) (Fin k) F) :
    (blockMat m i A).det = A.det := by
  have hL := blockSel_transpose_mul_self (F := F) h
  unfold blockMat
  set L : Matrix (Fin m) (Fin k) F := blockSel F m k i
  rw [Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc (A - 1) Lᵀ L, hL,
    Matrix.mul_one]
  simp

theorem conjTr_blockMat (σ : F ≃+* F) (A : Matrix (Fin k) (Fin k) F) :
    conjTr σ (blockMat m i A) = blockMat m i (conjTr σ A) := by
  have hL : (blockSel F m k i).map σ = blockSel F m k i := by
    ext a j
    simp only [Matrix.map_apply, blockSel_apply]
    split_ifs <;> simp
  have hLt : ((blockSel F m k i)ᵀ).map σ = (blockSel F m k i)ᵀ := by
    rw [Matrix.transpose_map, hL]
  have hN : (A - 1).map σ = A.map σ - 1 := by
    rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
  unfold blockMat conjTr
  rw [Matrix.map_add _ (map_add σ), Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.map_mul,
    Matrix.map_mul,
    hL, hLt, hN, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.mul_assoc]

@[expose] def blockMatHom (m i : ℕ) (h : i + k ≤ m) :
    Matrix (Fin k) (Fin k) F →* Matrix (Fin m) (Fin m) F where
  toFun := blockMat m i
  map_one' := blockMat_one
  map_mul' := blockMat_mul h

@[expose] def blockGL (m i : ℕ) (h : i + k ≤ m) : GL (Fin k) F →* GL (Fin m) F :=
  Units.map (blockMatHom m i h)

theorem coe_blockGL (h : i + k ≤ m) (g : GL (Fin k) F) :
    ((blockGL m i h g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      blockMat m i (g : Matrix (Fin k) (Fin k) F) :=
  rfl

theorem blockGL_mem_SUid (σ : F ≃+* F) (h : i + k ≤ m) {g : GL (Fin k) F} (hg : g ∈ SUid σ k) :
    blockGL m i h g ∈ SUid σ m := by
  obtain ⟨hdet, hiso⟩ := hg
  refine ⟨by rw [coe_blockGL, det_blockMat h, hdet], ?_⟩
  rw [coe_blockGL, conjTr_blockMat, ← blockMat_mul h, hiso, blockMat_one]

end BlockMat

section Defs

variable (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p]

abbrev Su (d : ℕ) : Type := ↥(SUid (unitaryInvolution K p f) d)

@[expose] noncomputable def blockEmb (m k i : ℕ) (h : i + k ≤ m) : Su K p f k →* Su K p f m :=
  ((blockGL (F := K) m i h).comp (SUid (unitaryInvolution K p f) k).subtype).codRestrict _
    fun g => blockGL_mem_SUid _ h g.2

variable {K p f}

theorem coe_blockEmb {m k i : ℕ} (h : i + k ≤ m) (g : Su K p f k) :
    ((blockEmb K p f m k i h g : Su K p f m) : GL (Fin m) K) =
      blockGL m i h (g : GL (Fin k) K) :=
  rfl

theorem coe_coe_blockEmb {m k i : ℕ} (h : i + k ≤ m) (g : Su K p f k) :
    (((blockEmb K p f m k i h g : Su K p f m) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      blockMat m i (((g : Su K p f k) : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) :=
  rfl

variable (K p f)

@[expose] noncomputable def blockEmb2 (n : ℕ) (i : Fin n) : Su K p f 2 →* Su K p f (n + 1) :=
  blockEmb K p f (n + 1) 2 i (by omega)

@[expose] noncomputable def blockEmb3 (n : ℕ) (i : Fin n) (h : (i : ℕ) + 1 < n) :
    Su K p f 3 →* Su K p f (n + 1) :=
  blockEmb K p f (n + 1) 3 i (by omega)

@[expose] noncomputable def B12 : Subgroup (Su K p f 3) :=
  (embSUid (unitaryInvolution K p f) 2).range

@[expose] noncomputable def B23 : Subgroup (Su K p f 3) :=
  (embSUid (unitaryInvolution K p f) 0).range

@[expose] def UnitaryBlockStandardPair {X : Type} [Group X] (W U V : Subgroup X) : Prop :=
  ∃ (θ : Su K p f 3 →* X) (c : Su K p f 3), θ.range = W ∧ θ.ker ≤ Subgroup.center (Su K p f 3) ∧
    ((((B12 K p f).map (MulAut.conj c⁻¹).toMonoidHom).map θ = U ∧
      ((B23 K p f).map (MulAut.conj c⁻¹).toMonoidHom).map θ = V) ∨
     (((B12 K p f).map (MulAut.conj c⁻¹).toMonoidHom).map θ = V ∧
      ((B23 K p f).map (MulAut.conj c⁻¹).toMonoidHom).map θ = U))

structure WeakPhanA {X : Type} [Group X] (n : ℕ) (U : Fin n → Subgroup X)
    (W : Fin n → Fin n → Subgroup X) : Prop where
  iso : ∀ i, Nonempty (Su K p f 2 ≃* U i)
  join : ∀ i j, i < j → W i j = U i ⊔ U j
  comm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ x ∈ U i, ∀ y ∈ U j, x * y = y * x
  pair : ∀ i j : Fin n, (j : ℕ) = i + 1 → UnitaryBlockStandardPair K p f (W i j) (U i) (U j)
  gen : ⨆ i, U i = ⊤

@[expose] def AdjacentTripleFour {X : Type} [Group X] {n : ℕ} (W : Fin n → Fin n → Subgroup X) :
    Prop :=
  ∀ i j k : Fin n, (j : ℕ) = i + 1 → (k : ℕ) = j + 1 →
    ∃ θ : Su K p f 4 →* X, θ.range = W i j ⊔ W j k ∧ θ.ker ≤ Subgroup.center (Su K p f 4)

structure PhanFamily (Y : Type) [Group Y] (n : ℕ) where
  ι : Fin n → (Su K p f 2 →* Y)
  θ : Fin n → (Su K p f 3 →* Y)
  left : ∀ i : Fin n, (i : ℕ) + 1 < n →
    (θ i).comp (embSUid (unitaryInvolution K p f) 2) = ι i
  right : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    (θ i).comp (embSUid (unitaryInvolution K p f) 0) = ι ⟨i + 1, h⟩
  comm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ a b, ι i a * ι j b = ι j b * ι i a

@[expose] def PhanUniversalAt (n : ℕ) : Prop :=
  ∀ {Y : Type} [Group Y] (F : PhanFamily K p f Y n), ∃ ψ : Su K p f (n + 1) →* Y,
    (∀ i : Fin n, ψ.comp (blockEmb2 K p f n i) = F.ι i) ∧
    (∀ (i : Fin n) (h : (i : ℕ) + 1 < n), ψ.comp (blockEmb3 K p f n i h) = F.θ i)

end Defs

@[expose] def PhanUniversal : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p],
    Nat.card K = (p ^ f) ^ 2 → 5 ≤ p ^ f → ∀ {n : ℕ}, 3 ≤ n → PhanUniversalAt K p f n

@[expose] def WeakPhanUnitaryRecognitionOdd : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p],
    Nat.card K = (p ^ f) ^ 2 → p ≠ 2 → ∀ {n : ℕ}, 3 ≤ n →
    ∀ {X : Type} [Group X] {U : Fin n → Subgroup X} {W : Fin n → Fin n → Subgroup X},
      WeakPhanA K p f n U W →
      (5 ≤ p ^ f ∨ (p ^ f = 3 ∧ 4 ≤ n ∧ AdjacentTripleFour K p f W)) →
      ∃ θ : Su K p f (n + 1) →* X, Function.Surjective θ ∧
        θ.ker ≤ Subgroup.center (Su K p f (n + 1))

end CFSG.ClassicalInvolution.Phan

end

namespace CFSG.ClassicalInvolution.Models
open Matrix
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

public theorem unitaryBlockStandardPair_map {X Y : Type} [Group X] [Group Y] {W U V : Subgroup X}
    (h : UnitaryBlockStandardPair K p f W U V) (φ : X →* Y) (hφ : Function.Injective φ) :
    UnitaryBlockStandardPair K p f (W.map φ) (U.map φ) (V.map φ) := by
  obtain ⟨θ, c, hrange, hker, h'⟩ := h
  refine ⟨φ.comp θ, c, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, hrange]
  · rwa [MonoidHom.ker_comp_of_injective θ φ hφ]
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← Subgroup.map_map, ← Subgroup.map_map, h1, h2]
      exact ⟨rfl, rfl⟩
    · right
      rw [← Subgroup.map_map, ← Subgroup.map_map, h1, h2]
      exact ⟨rfl, rfl⟩

end CFSG.ClassicalInvolution.Models

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open Matrix
open scoped MatrixGroups

public theorem ggPhanNSAGenAux_card_su_two (K : Type) [Field K] [Finite K] (p f : ℕ)
    [Fact p.Prime] [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) :
    Nat.card (Su K p f 2) = p ^ f * ((p ^ f) ^ 2 - 1) := by
  obtain ⟨P, hP⟩ := exists_wittMatrix (F := K) (p := p) (f := f) hK 2
  rw [← Nat.card_congr (conjEquiv P hP).toEquiv]
  exact CFSG.LieType.Steinberg.card_SU_two hK

end CFSG.StandardType

namespace CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups
variable {X : Type} [Group X]

public theorem unitaryBlockStandardPair_symm {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime]
    [CharP K p] {W U V : Subgroup X} (h : Phan.UnitaryBlockStandardPair K p f W U V) :
    Phan.UnitaryBlockStandardPair K p f W V U := by
  obtain ⟨θ, c, hr, hk, h1 | h1⟩ := h
  · exact ⟨θ, c, hr, hk, Or.inr h1⟩
  · exact ⟨θ, c, hr, hk, Or.inl h1⟩

end CFSG.ClassicalInvolution.Generic

namespace CFSG.ClassicalInvolution.PhanDn.QTwo
open Matrix
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem _root_.CFSG.StandardType.QTwo.qTwoS34_card_Su_two (hK : Nat.card K = 4) : Nat.card (Su K 2 1 2) = 6 := by
  have hF : Nat.card K = (2 ^ 1) ^ 2 := by rw [hK]; norm_num
  obtain ⟨P, hP⟩ := exists_wittMatrix (F := K) (p := 2) (f := 1) hF 2
  rw [← Nat.card_congr (conjEquiv P hP).toEquiv,
    CFSG.LieType.Steinberg.card_SU_two hF]
  norm_num

end CFSG.ClassicalInvolution.PhanDn.QTwo

namespace CFSG.ClassicalInvolution.PhanD4
open CFSG.LieType.Universal
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Phan (UnitaryBlockStandardPair Su B12 B23)
open CFSG.LieType.Steinberg
open scoped MatrixGroups commutatorElement
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

public theorem B12_inf_B23 : B12 K p f ⊓ B23 K p f = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨⟨A, rfl⟩, ⟨A', hA'⟩⟩
  rw [Subgroup.mem_bot]
  have h' := congrArg (fun g : Su K p f 3 => ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) hA'
  simp only [coe_embSUid] at h'
  have e00 := congrFun (congrFun h' 0) 0
  have e01 := congrFun (congrFun h' 0) 1
  have e10 := congrFun (congrFun h' 1) 0
  simp [embPair] at e00 e01 e10
  have hdet := A.2.1
  rw [Matrix.det_fin_two] at hdet
  have e11 : ((A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
    rw [← e00, ← e01, ← e10] at hdet
    simpa using hdet
  have hA1 : A = 1 := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    fin_cases i <;> fin_cases j <;> simp [← e00, ← e01, ← e10, e11]
  rw [hA1, map_one]

end CFSG.ClassicalInvolution.PhanD4

namespace CFSG.ClassicalInvolution.Phan.Q3G
open CFSG.ClassicalInvolution.Phan
open scoped Matrix

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.blockMat_map_SU {F F' : Type*} [Field F] [Field F'] (f : F →+* F') {m k i : Nat}
    (A : Matrix (Fin k) (Fin k) F) : (blockMat m i A).map f = blockMat m i (A.map f) := by
  have hL : (blockSel F m k i).map f = blockSel F' m k i := by
    ext a j
    simp only [Matrix.map_apply, blockSel_apply]
    split_ifs <;> simp
  have hLt : ((blockSel F m k i)ᵀ).map f = (blockSel F' m k i)ᵀ := by
    rw [Matrix.transpose_map, hL]
  have hN : (A - 1).map f = A.map f - 1 := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
  unfold blockMat
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul,
    Matrix.map_mul, hL, hLt, hN]

end CFSG.ClassicalInvolution.Phan.Q3G

namespace CFSG.ClassicalInvolution.RouteD
open CFSG.ClassicalInvolution.Phan
open CFSG.LieType.Universal
open scoped MatrixGroups

public theorem typeU_standardPair_symm {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime]
    [CharP K p] {X : Type} [Group X] {W U V : Subgroup X}
    (h : UnitaryBlockStandardPair K p f W U V) : UnitaryBlockStandardPair K p f W V U := by
  obtain ⟨θ, c, h1, h2, h3⟩ := h
  exact ⟨θ, c, h1, h2, h3.symm⟩

end CFSG.ClassicalInvolution.RouteD
