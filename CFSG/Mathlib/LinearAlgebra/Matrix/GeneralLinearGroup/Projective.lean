module

public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.AC
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_pgl_three_of_card_four {F : Type} [Field F] [Finite F] (hF : Nat.card F = 4) :
    Nat.card (Matrix.ProjGenLinGroup (Fin 3) F) = 60480 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card]; exact hF
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) F) = 181440 := by
    rw [Matrix.card_GL_field, hq]
    decide
  have hinj : Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin 3) : Fˣ → Matrix.GeneralLinearGroup (Fin 3) F) := by
    intro x y hxy
    apply Units.ext
    have h := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 3) F =>
      ((A : Matrix (Fin 3) (Fin 3) F) 0 0)) hxy
    simpa [Matrix.GeneralLinearGroup.scalar] using h
  have hcenter : Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) F)) = 3 := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_units, hF]
  let mkPGL : Matrix.GeneralLinearGroup (Fin 3) F →* Matrix.ProjGenLinGroup (Fin 3) F :=
    Matrix.ProjGenLinGroup.mk
  have hrange : mkPGL.range = ⊤ :=
    MonoidHom.range_eq_top.mpr Matrix.ProjGenLinGroup.mk_surjective
  have hindex : (Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) F)).index =
      Nat.card (Matrix.ProjGenLinGroup (Fin 3) F) := by
    calc
      (Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) F)).index = mkPGL.ker.index := by
        rw [Matrix.ProjGenLinGroup.ker_mk]
      _ = Nat.card mkPGL.range := Subgroup.index_ker mkPGL
      _ = Nat.card (Matrix.ProjGenLinGroup (Fin 3) F) := by rw [hrange]; simp
  have hmul := (Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) F)).index_mul_card
  rw [hindex, hcenter, hGL] at hmul
  omega

theorem eight_dvd_card_pgl2 {F : Type} [Field F] [Finite F] {p : ℕ} (hF : Nat.card F = p)
    (hp : Odd p) (hp1 : 1 < p) : 8 ∣ Nat.card (Matrix.ProjGenLinGroup (Fin 2) F) := by
  have := Fintype.ofFinite F
  obtain ⟨m, rfl⟩ := hp
  have hm : 1 ≤ m := by omega
  have hq : Fintype.card F = 2 * m + 1 := by rw [← Nat.card_eq_fintype_card, hF]
  have hGL : Nat.card (GL (Fin 2) F) = 4 * m * (m + 1) * ((2 * m + 1) * (2 * m)) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, hq]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [Nat.sub_eq_of_eq_add (show (2 * m + 1) ^ 2 = 4 * m * (m + 1) + 1 by ring),
      Nat.sub_eq_of_eq_add (show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m) + (2 * m + 1) by ring)]
  have hZ : Nat.card (Subgroup.center (GL (Fin 2) F)) = 2 * m := by
    have hinj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) :
        Fˣ →* GL (Fin 2) F) :=
      fun a b hab => by
        have := congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F) 0 0) hab
        exact Units.ext (by simpa using this)
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_units, hF]
    omega
  have h := (Subgroup.center (GL (Fin 2) F)).card_mul_index
  rw [hZ, hGL] at h
  have hP : Nat.card (Matrix.ProjGenLinGroup (Fin 2) F) = 4 * m * (m + 1) * (2 * m + 1) := by
    change (Subgroup.center (GL (Fin 2) F)).index = _
    have h2 : 2 * m * (Subgroup.center (GL (Fin 2) F)).index =
        2 * m * (4 * m * (m + 1) * (2 * m + 1)) := by
      rw [h]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  rw [hP]
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self m
  exact ⟨j * (2 * m + 1), by rw [show 4 * m * (m + 1) * (2 * m + 1) =
    4 * (m * (m + 1)) * (2 * m + 1) by ring, hj]; ring⟩

open Matrix in
theorem mk_scalar_mul {K : Type} [Field K] (u : Kˣ) (A : GL (Fin 3) K) :
    ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin 3) u * A) = ProjGenLinGroup.mk A := by
  rw [map_mul, ProjGenLinGroup.mk_scalar, one_mul]

section

open Matrix
variable {K : Type} [Field K]

theorem exists_conj_of_mk_comm {g t : GL (Fin 3) K}
    (h : ProjGenLinGroup.mk g * ProjGenLinGroup.mk t =
      ProjGenLinGroup.mk t * ProjGenLinGroup.mk g) :
    ∃ μ : Kˣ, g * t * g⁻¹ = GeneralLinearGroup.scalar (Fin 3) μ * t := by
  have h1 : ProjGenLinGroup.mk (g * t * g⁻¹ * t⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h, mul_inv_cancel_right, mul_inv_cancel]
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at h1
  obtain ⟨μ, hμ⟩ := h1
  refine ⟨μ, ?_⟩
  rw [hμ]
  group

theorem finite_pgl [Finite K] : Finite (ProjGenLinGroup (Fin 3) K) := by
  unfold ProjGenLinGroup
  infer_instance

end

section

open Matrix (ProjGenLinGroup)
open Matrix
variable {K : Type} [Field K]

theorem pgl_entries {A B : GL (Fin 3) K}
    (h : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B) :
    ∃ u : Kˣ, ∀ i k : Fin 3,
      (A : Matrix (Fin 3) (Fin 3) K) i k * u = (B : Matrix (Fin 3) (Fin 3) K) i k := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  refine ⟨u, fun i k => ?_⟩
  rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal]

end

section

open scoped MatrixGroups
open Matrix
variable {L : Type} [Field L] [CharP L 2]

set_option linter.unusedSectionVars false in
set_option linter.unusedSimpArgs false in
theorem exists_frobGL_fixed [IsAlgClosed L] {q : ℕ} (hq : 2 ≤ q) {Fr : L →+* L}
    (hFr : ∀ c, Fr c = c ^ q) (y : GL (Fin 3) L)
    (hy : ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map Fr y) = ProjGenLinGroup.mk y) :
    ∃ y' : GL (Fin 3) L, ProjGenLinGroup.mk y' = ProjGenLinGroup.mk y ∧
      Matrix.GeneralLinearGroup.map Fr y' = y' := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hy
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) (by omega : 0 < q - 1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact (Units.ne_zero u) hs.symm
  set su : Lˣ := Units.mk0 s hs0
  have hcen : ∀ g : GL (Fin 3) L, ∀ d : Lˣ, Matrix.GeneralLinearGroup.scalar (Fin 3) d * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 3) d := fun g d => by
    have := Subgroup.mem_center_iff.1 (show Matrix.GeneralLinearGroup.scalar (Fin 3) d ∈
      Subgroup.center (GL (Fin 3) L) by
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨d, rfl⟩) g
    exact this.symm
  have hmapS : ∀ d : Lˣ, Matrix.GeneralLinearGroup.map Fr (Matrix.GeneralLinearGroup.scalar
      (Fin 3) d) = Matrix.GeneralLinearGroup.scalar (Fin 3) (Units.map Fr.toMonoidHom d) := by
    intro d
    refine Units.ext ?_
    rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.scalar_apply,
      Matrix.diagonal_map (map_zero Fr)]
    rfl
  have hFy : Matrix.GeneralLinearGroup.map Fr y =
      y * (Matrix.GeneralLinearGroup.scalar (Fin 3) u)⁻¹ := eq_mul_inv_of_mul_eq hu
  have hunit : Units.map Fr.toMonoidHom su * u⁻¹ = su := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, su, Units.val_mk0, hFr]
    have hu0 : (u : L) ≠ 0 := Units.ne_zero u
    have hsq : s ^ q = s ^ (q - 1) * s := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsq, hs]
    field_simp
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 3) su * y, ?_, ?_⟩
  · rw [map_mul, ProjGenLinGroup.mk_scalar, one_mul]
  · set S : Lˣ →* GL (Fin 3) L := Matrix.GeneralLinearGroup.scalar (Fin 3) with hS
    calc Matrix.GeneralLinearGroup.map Fr (S su * y) =
          S (Units.map Fr.toMonoidHom su) * (y * (S u)⁻¹) := by
          rw [map_mul, hmapS, hFy]
      _ = y * (S (Units.map Fr.toMonoidHom su) * S u⁻¹) := by
          rw [← mul_assoc, hcen, mul_assoc, map_inv]
      _ = y * S su := by rw [← map_mul, hunit]
      _ = S su * y := (hcen y su).symm

end

section

universe u

theorem huppertXI13_card_pgl2
    {K : Type*} [Field K] [Finite K] :
    Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let GL2 := GL (Fin 2) K
  let PGL2 := Matrix.ProjGenLinGroup (Fin 2) K
  let centerGL := Subgroup.center GL2
  have hscalarInj : Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin 2) : Kˣ → GL2) := by
    intro x y hxy
    apply Units.ext
    have h := congrArg (fun A : GL2 =>
      ((A : Matrix (Fin 2) (Fin 2) K) 0 0)) hxy
    simpa [Matrix.GeneralLinearGroup.scalar] using h
  have hcenter : Nat.card centerGL = Nat.card K - 1 := by
    dsimp [centerGL, GL2]
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    calc
      Nat.card (Matrix.GeneralLinearGroup.scalar (Fin 2)).range = Nat.card Kˣ :=
        (Nat.card_congr (Equiv.ofInjective
          (Matrix.GeneralLinearGroup.scalar (Fin 2)) hscalarInj)).symm
      _ = Nat.card K - 1 := by
        simpa [Nat.card_eq_fintype_card] using Fintype.card_units K
  have hGL : Nat.card GL2 =
      (Nat.card K ^ 2 - 1) * (Nat.card K ^ 2 - Nat.card K) := by
    simpa [GL2, Fin.prod_univ_two] using
      (Matrix.card_GL_field (𝔽 := K) 2)
  let mkPGL : GL2 →* PGL2 := Matrix.ProjGenLinGroup.mk
  have hrange : mkPGL.range = ⊤ :=
    MonoidHom.range_eq_top.mpr Matrix.ProjGenLinGroup.mk_surjective
  have hindex : centerGL.index = Nat.card PGL2 := by
    calc
      centerGL.index = mkPGL.ker.index := by
        rw [Matrix.ProjGenLinGroup.ker_mk]
      _ = Nat.card mkPGL.range := Subgroup.index_ker mkPGL
      _ = Nat.card PGL2 := by rw [hrange]; simp
  have hmul := centerGL.index_mul_card
  rw [hindex, hcenter, hGL] at hmul
  have hdiff : Nat.card K ^ 2 - Nat.card K =
      Nat.card K * (Nat.card K - 1) := by
    rw [pow_two]
    calc
      Nat.card K * Nat.card K - Nat.card K =
          Nat.card K * Nat.card K - Nat.card K * 1 := by simp
      _ = Nat.card K * (Nat.card K - 1) :=
        (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hdiff] at hmul
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := K)))
  calc
    (Nat.card K - 1) * Nat.card PGL2 =
        Nat.card PGL2 * (Nat.card K - 1) := by ac_rfl
    _ = (Nat.card K ^ 2 - 1) *
        (Nat.card K * (Nat.card K - 1)) := hmul
    _ = (Nat.card K - 1) *
        (Nat.card K * (Nat.card K ^ 2 - 1)) := by ring

open Matrix in
theorem pgl_map_injective {k : Type u} {F : Type*} [Field k] [Field F]
    (i : k →+* F) : Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) i) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk U =>
    rw [MonoidHom.mem_ker, Matrix.ProjGenLinGroup.map_mk,
      Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hg
    obtain ⟨c, hc⟩ := hg
    apply Matrix.ProjGenLinGroup.mk_eq_one.mpr
    apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    refine ⟨U.val 0 0, Matrix.ext fun a b => i.injective ?_⟩
    have h00 : c = i (U.val 0 0) := by
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hc
      simpa only [Matrix.scalar_apply, Matrix.diagonal_apply, ite_true,
        Matrix.GeneralLinearGroup.map_apply] using hh
    have hab : (if a = b then c else 0) = i (U.val a b) := by
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M a b) hc
      simpa only [Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.GeneralLinearGroup.map_apply] using hh
    by_cases h : a = b
    · simpa only [Matrix.scalar_apply, Matrix.diagonal_apply, ite_eq_left h] using
        h00.symm.trans (by simpa only [ite_eq_left h] using hab)
    · simpa only [Matrix.scalar_apply, Matrix.diagonal_apply, ite_eq_right h, map_zero] using
        (by simpa only [ite_eq_right h] using hab : 0 = i (U.val a b))

section

open Matrix
variable {K : Type u} [Field K]

theorem nonscalar_of_ne_one {A : GL (Fin 2) K} (hA : ProjGenLinGroup.mk A ≠ 1) :
    ∀ c : K, (A : Matrix (Fin 2) (Fin 2) K) ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro c hc
  apply hA
  rw [ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact ⟨c, by rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

end

end

end CFSG
