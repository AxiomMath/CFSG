module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import Mathlib.LinearAlgebra.Matrix.Permutation

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearFlag

open Matrix

variable (n : ℕ) (K : Type*) [Field K]

@[expose] def flagSpace (i : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K ((fun j : Fin n => (Pi.single j (1 : K) : Fin n → K)) '' {j | (j : ℕ) < i})

variable {n K}

theorem mem_flagSpace {i : ℕ} {v : Fin n → K} :
    v ∈ flagSpace n K i ↔ ∀ j : Fin n, i ≤ (j : ℕ) → v j = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      intro j hj
      have hkj : k ≠ j := fun h => by
        subst h
        exact absurd hk (not_lt.mpr hj)
      simp [hkj.symm]
    | zero => intro j _; rfl
    | add x y _ _ hx hy => intro j hj; simp [hx j hj, hy j hj]
    | smul c x _ hx => intro j hj; simp [hx j hj]
  · intro hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : (j : ℕ) < i
    · have : (Pi.single j (v j) : Fin n → K) = v j • Pi.single j 1 := by
        ext k
        rcases eq_or_ne k j with rfl | h <;> simp [*]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hv j (not_lt.mp hj), Pi.single_zero]
      exact Submodule.zero_mem _

variable (n K)

@[simp]
theorem flagSpace_zero : flagSpace n K 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  funext j
  exact mem_flagSpace.mp hv j (Nat.zero_le _)

variable {n K}

theorem mul_apply_self_of_isUpperTriangular {M N : Matrix (Fin n) (Fin n) K}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (i : Fin n) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coe_inv_isUpperTriangular {A : SpecialLinearGroup (Fin n) K}
    (hA : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular) :
    ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).IsUpperTriangular := by
  have h : (A : Matrix (Fin n) (Fin n) K) *
      ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  have := Matrix.invertibleOfIsUnitDet (A : Matrix (Fin n) (Fin n) K)
    (by rw [A.prop]; exact isUnit_one)
  rw [← Matrix.inv_eq_right_inv h]
  exact blockTriangular_inv_of_blockTriangular hA

theorem coe_inv_mul_coe (A : SpecialLinearGroup (Fin n) K) :
    ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (A : Matrix (Fin n) (Fin n) K) = 1 := by
  have h : (A : Matrix (Fin n) (Fin n) K) *
      ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  exact mul_eq_one_comm.mp h

theorem coe_inv_apply_self_of_isUpperTriangular {A : SpecialLinearGroup (Fin n) K}
    (hA : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular) (i : Fin n) :
    (A : Matrix (Fin n) (Fin n) K) i i *
      ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 := by
  have h : (A : Matrix (Fin n) (Fin n) K) *
      ((A⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  rw [← mul_apply_self_of_isUpperTriangular hA (coe_inv_isUpperTriangular hA), h, one_apply_eq]

variable (n K)

@[expose] def upperTriangular : Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {A | ∀ i j : Fin n, j < i → (A : Matrix (Fin n) (Fin n) K) i j = 0}
  one_mem' := fun i j hij => by
    rw [SpecialLinearGroup.coe_one, one_apply_ne (ne_of_gt hij)]
  mul_mem' := fun {A B} hA hB i j hij => by
    have hA' : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hA _ _ h
    have hB' : (B : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hB _ _ h
    rw [SpecialLinearGroup.coe_mul]
    exact BlockTriangular.mul hA' hB' hij
  inv_mem' := fun {A} hA i j hij => by
    have hA' : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hA _ _ h
    exact coe_inv_isUpperTriangular hA' hij

variable {n K}

theorem mem_upperTriangular {A : SpecialLinearGroup (Fin n) K} :
    A ∈ upperTriangular n K ↔ ∀ i j : Fin n, j < i → (A : Matrix (Fin n) (Fin n) K) i j = 0 :=
  Iff.rfl

theorem mem_upperTriangular_iff_isUpperTriangular {A : SpecialLinearGroup (Fin n) K} :
    A ∈ upperTriangular n K ↔ (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

variable (n K)

@[expose] def unitriangular : Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {A | (∀ i j : Fin n, j < i → (A : Matrix (Fin n) (Fin n) K) i j = 0) ∧
    ∀ i : Fin n, (A : Matrix (Fin n) (Fin n) K) i i = 1}
  one_mem' := ⟨(upperTriangular n K).one_mem, fun i => by simp⟩
  mul_mem' := fun {A B} hA hB => ⟨(upperTriangular n K).mul_mem hA.1 hB.1, fun i => by
    have hA' : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hA.1 _ _ h
    have hB' : (B : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hB.1 _ _ h
    rw [SpecialLinearGroup.coe_mul, mul_apply_self_of_isUpperTriangular hA' hB', hA.2, hB.2,
      one_mul]⟩
  inv_mem' := fun {A} hA => ⟨(upperTriangular n K).inv_mem hA.1, fun i => by
    have hA' : (A : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hA.1 _ _ h
    have h := coe_inv_apply_self_of_isUpperTriangular hA' i
    rwa [hA.2, one_mul] at h⟩

variable {n K}

theorem mem_unitriangular {A : SpecialLinearGroup (Fin n) K} :
    A ∈ unitriangular n K ↔ (∀ i j : Fin n, j < i → (A : Matrix (Fin n) (Fin n) K) i j = 0) ∧
      ∀ i : Fin n, (A : Matrix (Fin n) (Fin n) K) i i = 1 :=
  Iff.rfl

variable (n K)

theorem unitriangular_le_upperTriangular : unitriangular n K ≤ upperTriangular n K :=
  fun _ hA => hA.1

theorem scalars_le_upperTriangular : scalars n K ≤ upperTriangular n K := by
  rintro A ⟨c, -, hA⟩ i j hij
  rw [hA, scalar_apply, diagonal_apply_ne _ (ne_of_gt hij)]

@[expose] def projUnitriangular : Subgroup (projectiveSL n K) :=
  (unitriangular n K).map (proj n K)

@[expose] def projUpperTriangular : Subgroup (projectiveSL n K) :=
  (upperTriangular n K).map (proj n K)

variable {n K}

@[expose] def stabilizer (W : Submodule K (Fin n → K)) : Subgroup (SpecialLinearGroup (Fin n) K)
    where
  carrier := {g | W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) = W}
  one_mem' := by
    change W.map (mulVecLin (1 : Matrix (Fin n) (Fin n) K)) = W
    rw [mulVecLin_one, Submodule.map_id]
  mul_mem' := fun {g h} hg hh => by
    have hg' : W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) = W := hg
    have hh' : W.map (mulVecLin (h : Matrix (Fin n) (Fin n) K)) = W := hh
    change W.map (mulVecLin ((g : Matrix (Fin n) (Fin n) K) * (h : Matrix (Fin n) (Fin n) K))) =
      W
    rw [mulVecLin_mul, Submodule.map_comp, hh', hg']
  inv_mem' := fun {g} hg => by
    have hg' : W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) = W := hg
    change W.map (mulVecLin ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) = W
    calc W.map (mulVecLin ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
        = (W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K))).map
            (mulVecLin ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
          rw [hg']
      _ = W := by
          rw [← Submodule.map_comp, ← mulVecLin_mul, coe_inv_mul_coe, mulVecLin_one,
            Submodule.map_id]

theorem mem_stabilizer {W : Submodule K (Fin n → K)} {g : SpecialLinearGroup (Fin n) K} :
    g ∈ stabilizer W ↔ W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) = W :=
  Iff.rfl

@[expose] def projStabilizer (W : Submodule K (Fin n → K)) : Subgroup (projectiveSL n K) :=
  (stabilizer W).map (proj n K)

theorem scalars_le_stabilizer (W : Submodule K (Fin n → K)) : scalars n K ≤ stabilizer W := by
  rintro g ⟨c, -, hg⟩
  change W.map (mulVecLin (g : Matrix (Fin n) (Fin n) K)) = W
  have hs : ∀ v : Fin n → K, scalar (Fin n) (c : K) *ᵥ v = (c : K) • v := fun v => by
    rw [scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  rw [hg]
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [mulVecLin_apply, hs]
    exact W.smul_mem (c : K) hv
  · refine ⟨((c⁻¹ : Kˣ) : K) • v, W.smul_mem _ hv, ?_⟩
    rw [mulVecLin_apply, hs, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]

variable (n K)

@[expose] def flagStabilizer (I : Set ℕ) : Subgroup (SpecialLinearGroup (Fin n) K) :=
  ⨅ i ∈ I, stabilizer (flagSpace n K i)

variable {n K}

theorem mem_flagStabilizer {I : Set ℕ} {g : SpecialLinearGroup (Fin n) K} :
    g ∈ flagStabilizer n K I ↔ ∀ i ∈ I, g ∈ stabilizer (flagSpace n K i) := by
  simp only [flagStabilizer, Subgroup.mem_iInf]

variable (n K)

@[simp]
theorem flagStabilizer_empty : flagStabilizer n K ∅ = ⊤ := by
  simp [flagStabilizer]

theorem scalars_le_flagStabilizer (I : Set ℕ) : scalars n K ≤ flagStabilizer n K I :=
  fun _ hg => mem_flagStabilizer.mpr fun _ _ => scalars_le_stabilizer _ hg

@[expose] def reflectionMatrix (i : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if ((a : ℕ) + 1 = i ∨ (a : ℕ) + 1 = i + 1) ∧ ((b : ℕ) + 1 = i ∨ (b : ℕ) + 1 = i + 1) then
      (if (a : ℕ) + 1 = i ∧ (b : ℕ) + 1 = i + 1 then -1
        else if (a : ℕ) + 1 = i + 1 ∧ (b : ℕ) + 1 = i then 1 else 0)
    else if a = b then 1 else 0

@[expose] def permMatrix (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = w b then 1 else 0

variable {n K}

theorem permMatrix_apply (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    permMatrix n K w a b = if a = w b then 1 else 0 :=
  rfl

theorem permMatrix_mulVec_single (w : Equiv.Perm (Fin n)) (j : Fin n) :
    permMatrix n K w *ᵥ Pi.single j 1 = Pi.single (w j) 1 := by
  ext a
  rw [mulVec_single, MulOpposite.op_one, one_smul]
  simp only [col_apply, permMatrix_apply, Pi.single_apply]

theorem permMatrix_eq (w : Equiv.Perm (Fin n)) : permMatrix n K w = (w⁻¹).permMatrix K := by
  ext a b
  simp only [permMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  congr 1
  apply propext
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]

theorem det_permMatrix (w : Equiv.Perm (Fin n)) :
    (permMatrix n K w).det = ((Equiv.Perm.sign w : ℤ) : K) := by
  rw [permMatrix_eq, det_permutation, Equiv.Perm.sign_inv]

theorem reflectionMatrix_eq (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    reflectionMatrix n K i =
      permMatrix n K (Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hin⟩) *
        diagonal (fun b : Fin n => if (b : ℕ) = i then -1 else 1) := by
  ext a b
  rw [mul_diagonal, permMatrix_apply, reflectionMatrix, of_apply, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | norm_num

theorem det_reflectionMatrix (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    (reflectionMatrix n K i).det = 1 := by
  have ha : (⟨i - 1, by omega⟩ : Fin n) ≠ ⟨i, hin⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  rw [reflectionMatrix_eq i hi hin, det_mul, det_permMatrix, Equiv.Perm.sign_swap ha, det_diagonal,
    Finset.prod_eq_single (⟨i, hin⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [ite_eq_right fun h => hb (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (n K)

@[expose] def reflection (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : SpecialLinearGroup (Fin n) K :=
  ⟨reflectionMatrix n K i, det_reflectionMatrix i hi hin⟩

@[simp]
theorem coe_reflection (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
    (reflection n K i hi hin : Matrix (Fin n) (Fin n) K) = reflectionMatrix n K i :=
  rfl

@[expose] def signedPermMatrix (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  diagonal (fun a : Fin n => if (a : ℕ) = 0 then ((Equiv.Perm.sign w : ℤ) : K) else 1) *
    permMatrix n K w

variable {n K}

theorem det_signedPermMatrix (w : Equiv.Perm (Fin n)) : (signedPermMatrix n K w).det = 1 := by
  rw [signedPermMatrix, det_mul, det_permMatrix, det_diagonal]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim w 1, map_one]
    simp
  · rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
    · rw [ite_eq_left rfl, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one]
    · intro b _ hb
      rw [ite_eq_right fun h => hb (Fin.ext h)]
    · intro h
      exact absurd (Finset.mem_univ _) h

variable (n K)

@[expose] def signedPermutation (w : Equiv.Perm (Fin n)) : SpecialLinearGroup (Fin n) K :=
  ⟨signedPermMatrix n K w, det_signedPermMatrix w⟩

@[simp]
theorem coe_signedPermutation (w : Equiv.Perm (Fin n)) :
    (signedPermutation n K w : Matrix (Fin n) (Fin n) K) = signedPermMatrix n K w :=
  rfl

end LinearFlag

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.Quasithin.H13.TorusComm
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped Pointwise
variable {k : Type} [Field k]

public theorem fieldAut_map_mem_upper (σ : k ≃+* k) {g : SpecialLinearGroup (Fin 3) k}
    (hg : g ∈ upperTriangular 3 k) :
    SpecialLinearGroup.map σ.toRingHom g ∈ upperTriangular 3 k := fun i j hij => by
  rw [SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    hg i j hij, map_zero]

end CFSG.Quasithin.H13.TorusComm

namespace CFSG.Quasithin.SzN15
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem _root_.CFSG.Quasithin.Vol2.KGNat.g_ginv_mulVec (A : SpecialLinearGroup (Fin 3) K) (v : Fin 3 → K) :
    (A : Matrix (Fin 3) (Fin 3) K) *ᵥ
      (((A⁻¹ : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (coe_inv_mul_coe A), Matrix.one_mulVec]

end CFSG.Quasithin.SzN15

namespace CFSG.RankThree.PartOne.AUTSL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type*} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem coe_inv_mulVec_mulVec {n : ℕ} (g : SpecialLinearGroup (Fin n) K) (w : Fin n → K) :
    ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, coe_inv_mul_coe, Matrix.one_mulVec]

end CFSG.RankThree.PartOne.AUTSL

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {F : Type} [Field F]

public theorem wcgapsp_unitri_entries {A : SpecialLinearGroup (Fin 3) F}
    (hA : A ∈ unitriangular 3 F) :
    ((A : Matrix (Fin 3) (Fin 3) F)) 0 0 = 1 ∧ ((A : Matrix (Fin 3) (Fin 3) F)) 1 1 = 1 ∧
      ((A : Matrix (Fin 3) (Fin 3) F)) 2 2 = 1 ∧ ((A : Matrix (Fin 3) (Fin 3) F)) 1 0 = 0 ∧
      ((A : Matrix (Fin 3) (Fin 3) F)) 2 0 = 0 ∧ ((A : Matrix (Fin 3) (Fin 3) F)) 2 1 = 0 := by
  obtain ⟨hlo, hdiag⟩ := mem_unitriangular.mp hA
  exact ⟨hdiag 0, hdiag 1, hdiag 2, hlo 1 0 (by decide), hlo 2 0 (by decide),
    hlo 2 1 (by decide)⟩

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.H13.Ch4.C135
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F] {u : SpecialLinearGroup (Fin 3) F}

public theorem ut_entries (hu : u ∈ unitriangular 3 F) :
    (u : Matrix (Fin 3) (Fin 3) F) = !![1, (u : Matrix (Fin 3) (Fin 3) F) 0 1,
      (u : Matrix (Fin 3) (Fin 3) F) 0 2; 0, 1, (u : Matrix (Fin 3) (Fin 3) F) 1 2; 0, 0, 1] := by
  obtain ⟨h1, h2⟩ := hu
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h2] <;> exact h1 _ _ (by decide)

end CFSG.Quasithin.H13.Ch4.C135

namespace CFSG.ASVolI
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem burnsideF411_mem_flag1 {w : Fin 3 → K} : w ∈ flagSpace 3 K 1 ↔ w 1 = 0 ∧ w 2 = 0 := by
  rw [mem_flagSpace]
  constructor
  · intro h
    exact ⟨h 1 le_rfl, h 2 (by decide)⟩
  · rintro ⟨h1, h2⟩ j hj
    fin_cases j
    · simp at hj
    · exact h1
    · exact h2

end CFSG.ASVolI

namespace CFSG.RankThree.PartTwo.Sec19.Step1910Proof
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F]

public theorem _root_.CFSG.ASVolI.burnsideF45_single_mem_flag_one : (Pi.single 0 1 : Fin 3 → F) ∈ flagSpace 3 F 1 :=
  mem_flagSpace.mpr fun j hj => Pi.single_eq_of_ne (by rintro rfl; simp at hj) _

end CFSG.RankThree.PartTwo.Sec19.Step1910Proof

namespace CFSG.RankThree.PartTwo.Sec19.Step1910Proof
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F]

public theorem single_one_mem_flagSpace_two : (Pi.single 1 1 : Fin 3 → F) ∈ flagSpace 3 F 2 :=
  mem_flagSpace.mpr fun j hj => Pi.single_eq_of_ne (by rintro rfl; simp at hj) _

end CFSG.RankThree.PartTwo.Sec19.Step1910Proof

namespace CFSG.Quasithin.H13.KGX27
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups

public theorem _root_.CFSG.ASVolI.burnsideC135_transvection_mem_ut {K : Type} [Field K] {i j : Fin 3} (hij : i < j) (c : K) :
    SpecialLinearGroup.transvection (ne_of_lt hij) c ∈ unitriangular 3 K := by
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · rw [SpecialLinearGroup.transvection_coe]
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply_ne (ne_of_lt hba).symm,
      zero_add]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact absurd (hij.trans hba) (lt_irrefl _)
    · rfl
  · rw [SpecialLinearGroup.transvection_coe]
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply_eq]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) (ne_of_lt hij)
    · rw [add_zero]

end CFSG.Quasithin.H13.KGX27

namespace CFSG.Quasithin.H13.Ch9.L34T
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {k : Type} [Field k]

public theorem _root_.CFSG.Quasithin.H13.P31X.l3r_pow_diag {M : Matrix (Fin 3) (Fin 3) k} (hM : M.IsUpperTriangular) (n : ℕ)
    (i : Fin 3) : (M ^ n) i i = M i i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_self_of_isUpperTriangular (hM.pow n) hM, ih, pow_succ]

end CFSG.Quasithin.H13.Ch9.L34T

namespace CFSG.LieType.SteinbergBR
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type*} [Field K]

public theorem _root_.CFSG.AGLEmbedding.ToralCensus.single_mem_flagSpace_of_lt {n : ℕ} {i : ℕ} {j : Fin n} (hj : (j : ℕ) < i) :
    (Pi.single j (1 : K) : Fin n → K) ∈ flagSpace n K i :=
  Submodule.subset_span ⟨j, hj, rfl⟩

end CFSG.LieType.SteinbergBR

namespace CFSG.ASVolI
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem burnsideF411_l3_stab_mulVec {W : Submodule K (Fin 3 → K)} {s : SpecialLinearGroup (Fin 3) K}
    (hs : s ∈ stabilizer W) {w : Fin 3 → K} (hw : w ∈ W) :
    (s : Matrix (Fin 3) (Fin 3) K) *ᵥ w ∈ W := by
  have : (s : Matrix (Fin 3) (Fin 3) K) *ᵥ w ∈ W.map (mulVecLin (s : Matrix (Fin 3) (Fin 3) K)) :=
    ⟨w, hw, rfl⟩
  rwa [mem_stabilizer.mp hs] at this

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
open Subgroup
variable {K : Type*} [Field K] {n : ℕ}

public theorem _root_.CFSG.Quasithin.H13.conj_mem_unitriangular_ch615 {b u : SpecialLinearGroup (Fin n) K}
    (hb : b ∈ upperTriangular n K) (hu : u ∈ unitriangular n K) :
    b * u * b⁻¹ ∈ unitriangular n K := by
  have hb' : (b : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
    mem_upperTriangular_iff_isUpperTriangular.mp hb
  have hu' : (u : Matrix (Fin n) (Fin n) K).IsUpperTriangular := fun _ _ h => hu.1 _ _ h
  have hbinv := coe_inv_isUpperTriangular hb'
  refine ⟨(upperTriangular n K).mul_mem (mul_mem hb (unitriangular_le_upperTriangular n K hu))
    (inv_mem hb), fun i => ?_⟩
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    mul_apply_self_of_isUpperTriangular (hb'.mul hu') hbinv,
    mul_apply_self_of_isUpperTriangular hb' hu', hu.2 i, mul_one,
    coe_inv_apply_self_of_isUpperTriangular hb' i]

end CFSG.LocalAnalysis.ComponentInitial.LinearFlag

namespace CFSG.RankThree.PartTwo.Sec19.Step1910Proof
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F]

end CFSG.RankThree.PartTwo.Sec19.Step1910Proof

namespace CFSG.Quasithin.SzN15
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem _root_.CFSG.Quasithin.Vol2.KGNat.ginv_g_mulVec (A : SpecialLinearGroup (Fin 3) K) (v : Fin 3 → K) :
    ((A⁻¹ : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ
      ((A : Matrix (Fin 3) (Fin 3) K) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, coe_inv_mul_coe, Matrix.one_mulVec]

end CFSG.Quasithin.SzN15

namespace CFSG.AGLEmbedding.ToralCensus
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
variable {K : Type*} [Field K] {n : ℕ}

public theorem apply_eq_zero_of_mem_stabilizer_flagSpace {d : ℕ} {x : SpecialLinearGroup (Fin n) K}
    (hx : x ∈ stabilizer (flagSpace n K d)) {k l : Fin n} (hl : (l : ℕ) < d)
    (hk : d ≤ (k : ℕ)) : (x : Matrix (Fin n) (Fin n) K) k l = 0 := by
  have hc : (x : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single l 1 ∈ flagSpace n K d :=
    (mem_stabilizer.mp hx) ▸ ⟨_, single_mem_flagSpace_of_lt hl, rfl⟩
  simpa [Matrix.mulVec_single_one] using mem_flagSpace.mp hc k hk

end CFSG.AGLEmbedding.ToralCensus

namespace CFSG.Quasithin.H13.L3318
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped commutatorElement
variable {K : Type} [Field K]

public theorem flagStabilizer_singleton {n : ℕ} (i : ℕ) :
    flagStabilizer n K {i} = stabilizer (flagSpace n K i) := by
  ext g
  rw [mem_flagStabilizer]
  simp

end CFSG.Quasithin.H13.L3318

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {n : ℕ} {K : Type} [Field K]

public theorem mulVec_mem_of_mem_stabilizer {W : Submodule K (Fin n → K)}
    {s : SpecialLinearGroup (Fin n) K} (hs : s ∈ stabilizer W) {w : Fin n → K} (hw : w ∈ W) :
    (s : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W := by
  have hs' : W.map (mulVecLin (s : Matrix (Fin n) (Fin n) K)) = W := hs
  have : (s : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W.map (mulVecLin (s : Matrix (Fin n) (Fin n) K)) :=
    ⟨w, hw, mulVecLin_apply _ _⟩
  rwa [hs'] at this

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.StandardType.GGLinRad
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type*} [Field F] {n : ℕ}

public theorem stabilizer_mulVec_mem {W : Submodule F (Fin n → F)}
    {g : SpecialLinearGroup (Fin n) F} (hg : g ∈ stabilizer W) {w : Fin n → F} (hw : w ∈ W) :
    (g : Matrix (Fin n) (Fin n) F) *ᵥ w ∈ W := by
  have hmap : W.map (mulVecLin (g : Matrix (Fin n) (Fin n) F)) = W := mem_stabilizer.mp hg
  rw [← hmap, Submodule.mem_map]
  exact ⟨w, hw, by rw [Matrix.mulVecLin_apply]⟩

end CFSG.StandardType.GGLinRad

namespace CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

public theorem _root_.CFSG.QuasithinUnique.K1.transvection_mem_unitriangular {i j : Fin n} (h : i < j) (c : K) :
    SpecialLinearGroup.transvection h.ne c ∈ unitriangular n K := by
  rw [mem_unitriangular, SpecialLinearGroup.transvection_coe]
  refine ⟨fun r s hrs => ?_, fun r => ?_⟩
  · rw [Matrix.add_apply, one_apply_ne hrs.ne', single_apply, ite_eq_right_iff.mpr, add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd (h.trans hrs) (lt_irrefl _)
  · rw [Matrix.add_apply, one_apply_eq, single_apply, ite_eq_right_iff.mpr, add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd h (lt_irrefl _)

end CFSG.LocalAnalysis.ComponentInitial.LinearFlag

namespace CFSG.LocalAnalysis.GLTheoremA.S267.BadExc.TwE6Vtw
variable {K : Type} [Field K] [Finite K] {ℓ : ℕ} [CharP K ℓ]

omit [Finite K] [CharP K ℓ] in
public theorem permMatrix_apply (π : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    (π.permMatrix K) i j = if π i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end CFSG.LocalAnalysis.GLTheoremA.S267.BadExc.TwE6Vtw
