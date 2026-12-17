module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Lean.Elab.Tactic.Omega.MinNatAbs

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_involution_psl2 (F : Type*) [Field F] :
    ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, x ≠ 1 ∧ x ^ 2 = 1 := by
  have hdet : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  let w : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; -1, 0], hdet⟩
  refine ⟨QuotientGroup.mk w, ?_, ?_⟩
  · intro h
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨r, -, hr⟩ := h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) hr
    simp [w] at this
  · rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by norm_num, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul]
    show _ = !![0, 1; -1, 0] * !![0, 1; -1, 0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

open Matrix in
theorem isSimple_psl2 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod r)) := by
  have := Fact.mk hr
  exact Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)

section

open scoped MatrixGroups
variable {p : ℕ} [Fact p.Prime]

theorem isSimpleGroup_psl (hp5 : 5 ≤ p) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)

end

section

theorem psl2_nonabelian {F : Type} [Field F] [Finite F] (h4 : 4 ≤ Nat.card F) :
    ∃ a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, a * b ≠ b * a := by
  have hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    obtain ⟨x, hx⟩ : IsCyclic Fˣ := by infer_instance
    refine ⟨x, Units.ne_zero x, fun h ↦ ?_⟩
    grw [Nat.card_eq_card_units_add_one F, ← orderOf_eq_card_of_forall_mem_zpowers hx,
      orderOf_le_of_pow_eq_one zero_lt_two (Units.ext <| by simpa using h)] at h4
    omega
  by_contra hcomm
  have hc : ∀ a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, a * b = b * a :=
    fun a b => by_contra fun h => hcomm ⟨a, b, h⟩
  have htop := SL2Simple.PSL_commutator_eq_top hF
  have hbot : commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact hc y x
  obtain ⟨a, ha⟩ := exists_ne (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
  have hmem : a ∈ commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    htop ▸ Subgroup.mem_top a
  rw [hbot, Subgroup.mem_bot] at hmem
  exact ha hmem

section

variable (K : Type*) [Field K]

theorem two_dvd_card_PSL2 [Finite K] :
    2 ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) := by
  obtain ⟨w, hw0⟩ : ∃ w : Matrix.SpecialLinearGroup (Fin 2) K,
      (w : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] :=
    ⟨⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩, rfl⟩
  have hw2 : w ^ 2 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by simp, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_two, hw0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  have hw : w ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    rintro ⟨r, -, hr⟩
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hr
    simp [hw0, Matrix.scalar_apply] at this
  have h2 : (QuotientGroup.mk w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hw2
  have h1 : (QuotientGroup.mk w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    exact hw
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_dvd_natCard (QuotientGroup.mk w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K)
  rwa [orderOf_eq_prime h2 h1] at h

end

end

end CFSG

end

namespace CFSG.Quasithin.A313

public theorem card_rootsOfUnity_two {K : Type*} [Field K] (hchar : (2 : K) ≠ 0) :
    Nat.card (rootsOfUnity 2 K) = 2 := by
  classical
  let z : rootsOfUnity 2 K :=
    ⟨(-1 : Kˣ), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp [pow_two]⟩
  have hz : z ≠ (1 : rootsOfUnity 2 K) := by
    intro hz
    have hvU : (-1 : Kˣ) = 1 := by
      simpa [z] using congrArg (fun x : rootsOfUnity 2 K ↦ (x : Kˣ)) hz
    have hv' : (-1 : K) = 1 := congrArg Units.val hvU
    apply hchar
    calc (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hv']
      _ = 0 := by ring
  apply (Nat.card_eq_two_iff' (1 : rootsOfUnity 2 K)).2
  refine ⟨z, hz, ?_⟩
  intro y hy
  have hyPow : (y : Kˣ) ^ 2 = 1 := (mem_rootsOfUnity 2 (y : Kˣ)).mp y.property
  let a : K := ((y : Kˣ) : K)
  have hyPow' : a ^ 2 = 1 := by simpa [a] using congrArg Units.val hyPow
  have hfactor : (a - 1) * (a + 1) = 0 := by
    calc (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = 0 := by rw [hyPow']; ring
  rcases mul_eq_zero.mp hfactor with hminus | hplus
  · exfalso
    apply hy
    apply Subtype.ext
    apply Units.ext
    change a = 1
    exact sub_eq_zero.mp hminus
  · apply Subtype.ext
    apply Units.ext
    change a = -1
    exact eq_neg_of_add_eq_zero_left hplus

end CFSG.Quasithin.A313
