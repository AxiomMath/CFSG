module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearFlag

open Matrix

variable (n : ℕ) (K : Type*) [Field K]

@[expose] def scalars : Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {A | ∃ c : Kˣ, c ^ n = 1 ∧
    (A : Matrix (Fin n) (Fin n) K) = scalar (Fin n) (c : K)}
  one_mem' := ⟨1, one_pow n, by simp⟩
  mul_mem' := by
    rintro A B ⟨c, hc, hA⟩ ⟨d, hd, hB⟩
    refine ⟨c * d, by rw [mul_pow, hc, hd, one_mul], ?_⟩
    rw [SpecialLinearGroup.coe_mul, hA, hB, Units.val_mul, map_mul]
  inv_mem' := by
    rintro A ⟨c, hc, hA⟩
    refine ⟨c⁻¹, by rw [inv_pow, hc, inv_one], ?_⟩
    set B : Matrix (Fin n) (Fin n) K := ((A⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) with hB
    have h1 : (A : Matrix (Fin n) (Fin n) K) * B = 1 := by
      rw [hB, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    calc B = scalar (Fin n) ((c⁻¹ : Kˣ) : K) * (scalar (Fin n) (c : K) * B) := by
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
            one_mul]
      _ = scalar (Fin n) ((c⁻¹ : Kˣ) : K) := by rw [← hA, h1, mul_one]

variable {n K}

theorem mem_scalars {A : SpecialLinearGroup (Fin n) K} :
    A ∈ scalars n K ↔ ∃ c : Kˣ, c ^ n = 1 ∧
      (A : Matrix (Fin n) (Fin n) K) = scalar (Fin n) (c : K) :=
  Iff.rfl

@[expose] def scalarElement (c : Kˣ) (hc : c ^ n = 1) : SpecialLinearGroup (Fin n) K :=
  ⟨scalar (Fin n) (c : K), by
    rw [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Units.val_pow_eq_pow_val, hc, Units.val_one]⟩

@[simp]
theorem coe_scalarElement (c : Kˣ) (hc : c ^ n = 1) :
    (scalarElement c hc : Matrix (Fin n) (Fin n) K) = scalar (Fin n) (c : K) :=
  rfl

theorem scalarElement_mem_scalars (c : Kˣ) (hc : c ^ n = 1) :
    scalarElement c hc ∈ scalars n K :=
  ⟨c, hc, rfl⟩

variable (n K)

theorem scalars_eq_center : scalars n K = Subgroup.center (SpecialLinearGroup (Fin n) K) := by
  ext A
  rw [mem_scalars, SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨c, hc, hA⟩
    exact ⟨c, by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one], hA.symm⟩
  · rintro ⟨r, hr, hA⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, one_pow 0, ?_⟩
      ext i
      exact i.elim0
    · have hr0 : r ≠ 0 := by
        rintro rfl
        rw [zero_pow hn.ne'] at hr
        exact zero_ne_one hr
      refine ⟨Units.mk0 r hr0, ?_, hA.symm⟩
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, hr, Units.val_one]

theorem scalars_le_center : scalars n K ≤ Subgroup.center (SpecialLinearGroup (Fin n) K) :=
  (scalars_eq_center n K).le

instance scalars_normal : (scalars n K).Normal :=
  Subgroup.normal_of_le_center (scalars_le_center n K)

abbrev projectiveSL : Type _ :=
  SpecialLinearGroup (Fin n) K ⧸ scalars n K

@[expose] def proj : SpecialLinearGroup (Fin n) K →* projectiveSL n K :=
  QuotientGroup.mk' (scalars n K)

theorem proj_surjective : Function.Surjective (proj n K) :=
  QuotientGroup.mk'_surjective _

@[simp]
theorem ker_proj : (proj n K).ker = scalars n K :=
  QuotientGroup.ker_mk' _

variable {n K}

theorem proj_eq_one_iff {A : SpecialLinearGroup (Fin n) K} : proj n K A = 1 ↔ A ∈ scalars n K :=
  QuotientGroup.eq_one_iff A

theorem proj_eq_proj_iff {A B : SpecialLinearGroup (Fin n) K} :
    proj n K A = proj n K B ↔ A⁻¹ * B ∈ scalars n K :=
  QuotientGroup.eq

@[expose] def elationGenerators (L : Submodule K (Fin n → K)) :
    Set (SpecialLinearGroup (Fin n) K) :=
  {A | (∀ v : Fin n → K, ((A : Matrix (Fin n) (Fin n) K) - 1) *ᵥ v ∈ L) ∧
    ∀ v ∈ L, ((A : Matrix (Fin n) (Fin n) K) - 1) *ᵥ v = 0}

theorem mem_elationGenerators {L : Submodule K (Fin n → K)} {A : SpecialLinearGroup (Fin n) K} :
    A ∈ elationGenerators L ↔ (∀ v : Fin n → K, ((A : Matrix (Fin n) (Fin n) K) - 1) *ᵥ v ∈ L) ∧
      ∀ v ∈ L, ((A : Matrix (Fin n) (Fin n) K) - 1) *ᵥ v = 0 :=
  Iff.rfl

@[expose] def elationSubgroup (L : Submodule K (Fin n → K)) :
    Subgroup (SpecialLinearGroup (Fin n) K) :=
  Subgroup.closure (elationGenerators L)

theorem elationGenerators_subset (L : Submodule K (Fin n → K)) :
    elationGenerators L ⊆ elationSubgroup L :=
  Subgroup.subset_closure

theorem mem_elationSubgroup_of_mem {L : Submodule K (Fin n → K)}
    {A : SpecialLinearGroup (Fin n) K} (hA : A ∈ elationGenerators L) :
    A ∈ elationSubgroup L :=
  Subgroup.subset_closure hA

theorem one_mem_elationGenerators (L : Submodule K (Fin n → K)) :
    (1 : SpecialLinearGroup (Fin n) K) ∈ elationGenerators L := by
  refine ⟨fun v => ?_, fun v _ => ?_⟩ <;>
    simp only [SpecialLinearGroup.coe_one, sub_self, zero_mulVec, Submodule.zero_mem]

@[expose] def projElationSubgroup (L : Submodule K (Fin n → K)) :
    Subgroup (projectiveSL n K) :=
  (elationSubgroup L).map (proj n K)

theorem mem_projElationSubgroup {L : Submodule K (Fin n → K)} {x : projectiveSL n K} :
    x ∈ projElationSubgroup L ↔ ∃ A ∈ elationSubgroup L, proj n K A = x :=
  Subgroup.mem_map

theorem proj_mem_projElationSubgroup {L : Submodule K (Fin n → K)}
    {A : SpecialLinearGroup (Fin n) K} (hA : A ∈ elationSubgroup L) :
    proj n K A ∈ projElationSubgroup L :=
  Subgroup.mem_map_of_mem _ hA

end LinearFlag

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input289b
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] [CharP F 2] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.L3Lin.mul_conj_mul_inv_Y (α : MulAut (projectiveSL 3 F)) (y : projectiveSL 3 F) :
    α * MulAut.conj y * α⁻¹ = MulAut.conj (α y) := by
  ext m
  simp [MulAut.mul_apply, map_mul, map_inv]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input289b

namespace CFSG.Quasithin.H13.U35A6

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155R1.factorization_three_sq_mul {m : ℕ} (hm : ¬ 3 ∣ m) : (3 ^ 2 * m).factorization 3 = 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero 3)
  rw [Nat.factorization_mul (by norm_num) hm0, add_apply, Nat.factorization_pow,
    smul_apply, Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd hm]
  rfl

end CFSG.Quasithin.H13.U35A6

namespace CFSG.StandardType.SCFourCover
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K]

public theorem slScalar_eq_one_of_pow_three [Finite K] (h3 : ¬ 3 ∣ Nat.card K - 1) {d : ℕ}
    {g : SpecialLinearGroup (Fin d) K} (hg : g ∈ scalars d K) (hg3 : g ^ 3 = 1) : g = 1 := by
  obtain ⟨c, -, hc⟩ := mem_scalars.mp hg
  ext i j
  have hpow := Matrix.SpecialLinearGroup.coe_pow g 3
  rw [hg3, Matrix.SpecialLinearGroup.coe_one, hc, scalar_apply, diagonal_pow] at hpow
  have h4 := congrArg (fun M : Matrix (Fin d) (Fin d) K => M i i) hpow
  simp only [one_apply_eq, diagonal_apply_eq, Pi.pow_apply] at h4
  have hc3 : c ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, ← h4, Units.val_one])
  have hcop : Nat.Coprime 3 (Nat.card Kˣ) := by
    rw [Nat.card_units]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  have ho : orderOf c = 1 := by
    have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc3) (orderOf_dvd_natCard c)
    rw [Nat.Coprime.gcd_eq_one hcop] at h
    exact Nat.dvd_one.mp h
  rw [hc, orderOf_eq_one_iff.mp ho, Units.val_one, map_one]
  rfl

end CFSG.StandardType.SCFourCover

namespace CFSG.ASVolI
variable {K : Type} [Field K]

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag in
public theorem burnsideF48_proj_eq_mat {A B : Matrix.SpecialLinearGroup (Fin 3) K}
    (h : proj 3 K A = proj 3 K B) :
    ∃ c : K, (B : Matrix (Fin 3) (Fin 3) K) = (A : Matrix (Fin 3) (Fin 3) K) * Matrix.scalar (Fin 3) c := by
  obtain ⟨c, -, hc⟩ := mem_scalars.1 (proj_eq_proj_iff.1 h)
  refine ⟨(c : K), ?_⟩
  have hB : B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
  rw [hB, Matrix.SpecialLinearGroup.coe_mul, hc]

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256d
open CFSG.LocalAnalysis.ComponentInitial

public theorem exists_surjective_map_proj {n : ℕ} {k : Type} [Field k] {G : Type*} [Group G]
    {S : Subgroup (Matrix.SpecialLinearGroup (Fin n) k)} (e : G ≃* S) :
    ∃ f : G →* ↥(S.map (LinearFlag.proj n k)), Function.Surjective f ∧ f.ker ≤ Subgroup.center G := by
  refine ⟨((LinearFlag.proj n k).subgroupMap S).comp e.toMonoidHom,
    (MonoidHom.subgroupMap_surjective _ S).comp e.surjective, fun g hg => ?_⟩
  have h1 : LinearFlag.proj n k (e g : Matrix.SpecialLinearGroup (Fin n) k) = 1 :=
    congrArg Subtype.val hg
  have h2 : (e g : Matrix.SpecialLinearGroup (Fin n) k) ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin n) k) :=
    LinearFlag.scalars_le_center n k (LinearFlag.proj_eq_one_iff.1 h1)
  rw [Subgroup.mem_center_iff]
  intro y
  apply e.injective
  rw [map_mul, map_mul]
  exact Subtype.ext (Subgroup.mem_center_iff.1 h2 (e y))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256d

namespace CFSG.OddStandard.AltStdSec.SwapPartner
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
variable {K : Type*} [Field K]

public theorem _root_.CFSG.SeitzReduction.LinearPilot.scalars_four_eq_bot_of_card_four (hK : Nat.card K = 4) : scalars 4 K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro A hA
  rw [mem_scalars] at hA
  obtain ⟨c, hc, hAeq⟩ := hA
  have hcard : Nat.card Kˣ = 3 := by
    rw [Nat.card_units K, hK]
  have hc3 : c ^ 3 = 1 := by
    simpa [hcard] using pow_card_eq_one' (x := c)
  have hc1 : c = 1 := by
    have h4 : c ^ 4 = c ^ 3 * c := by
      rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ]
    have h : c ^ 3 * c = 1 := by rw [← h4]; exact hc
    rw [hc3, one_mul] at h
    exact h
  have hA1 : (A : Matrix (Fin 4) (Fin 4) K) = 1 := by
    rw [hAeq, hc1]
    simp
  exact Subtype.ext hA1

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.LocalAnalysis.SteinbergCD
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type*} [Field K]

public theorem scalars_pow_three {z : SpecialLinearGroup (Fin 3) K} (hz : z ∈ scalars 3 K) :
    z ^ 3 = 1 := by
  obtain ⟨c, hc, hz⟩ := mem_scalars.1 hz
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, hz, Matrix.SpecialLinearGroup.coe_one, ← map_pow,
    ← Units.val_pow_eq_pow_val, hc, Units.val_one, map_one]

end CFSG.LocalAnalysis.SteinbergCD

namespace CFSG.OddStandard.AltStdSec.SwapPartner
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
variable {K : Type*} [Field K]

public theorem proj_four_injective (hK : Nat.card K = 4) : Function.Injective (proj 4 K) :=
  (MonoidHom.ker_eq_bot_iff _).1 (by rw [ker_proj, SeitzReduction.LinearPilot.scalars_four_eq_bot_of_card_four hK])

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.Quasithin.SBd8
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem scalars_three_eq_bot (h3 : ¬ 3 ∣ Nat.card F - 1) : scalars 3 F = ⊥ := by
  ext A
  rw [mem_scalars, Subgroup.mem_bot]
  constructor
  · rintro ⟨c, hc, hA⟩
    have h1 : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc
    have h2 : orderOf c ∣ Nat.card F - 1 := by
      rw [← Nat.card_units]
      exact orderOf_dvd_natCard _
    have hcop : Nat.Coprime 3 (Nat.card F - 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
    have hc1 : c = 1 :=
      orderOf_eq_one_iff.1 ((Nat.Coprime.coprime_dvd_left h1 hcop).eq_one_of_dvd h2)
    subst hc1
    apply Subtype.ext
    rw [hA]
    simp
  · rintro rfl
    exact ⟨1, one_pow 3, by simp⟩

end CFSG.Quasithin.SBd8

namespace CFSG.ComponentClassification.GSThmB.Catalog7L4
open Matrix
variable {k : Type} [Field k]

public theorem sl_ext {n : ℕ} {A B : SpecialLinearGroup (Fin n) k}
    (h : (A : Matrix (Fin n) (Fin n) k) = (B : Matrix (Fin n) (Fin n) k)) : A = B :=
  Subtype.ext h

end CFSG.ComponentClassification.GSThmB.Catalog7L4

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk41R
open Subgroup
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem scalars_pow_three {w : SpecialLinearGroup (Fin 3) F} (hw : w ∈ scalars 3 F) : w ^ 3 = 1 := by
  obtain ⟨c, hc, hwc⟩ := mem_scalars.mp hw
  have hc3 : c * c * c = 1 := by
    rw [← pow_three']
    exact hc
  have h2 : w ^ 3 = w * w * w := pow_three' w
  have hc3' : (c : F) * c * c = 1 := by
    have := congrArg (fun u : Fˣ => (u : F)) hc3
    simpa using this
  rw [h2]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hwc, Matrix.mul_apply, hc3', Matrix.scalar_apply, Matrix.diagonal_apply]

end CFSG.GH74.GLS.IVK.Proofs2.Ivk41R

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzExcOpenRest4Griess

public theorem comm_aux {R : Type*} [Ring R] (p q r : R) (hpp : p * p = 0) (hqq : q * q = 0)
    (hqp : q * p = 0) (hpq : p * q = r) (hrp : r * p = 0) (hrq : r * q = 0) :
    (1 + p) * (1 + q) * (1 + -p) * (1 + -q) = 1 + r := by
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul, hpp, hqq, hqp, hpq, hrp, hrq,
    add_zero]
  abel

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzExcOpenRest4Griess

namespace CFSG.LocalAnalysis.GLTheoremA.S267Z.Lin3
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped commutatorElement
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem exists_scalar_of_mem_center {z : SpecialLinearGroup (Fin 3) K}
    (hz : z ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K)) :
    ∃ c : K, c ^ 3 = 1 ∧ (z : Matrix (Fin 3) (Fin 3) K) = scalar (Fin 3) c := by
  rw [← scalars_eq_center] at hz
  obtain ⟨c, hc3, hc⟩ := mem_scalars.1 hz
  exact ⟨c, by simpa using congrArg Units.val hc3, hc⟩

end CFSG.LocalAnalysis.GLTheoremA.S267Z.Lin3

namespace CFSG.SeitzReduction.LinearPilot.InvPlacement
open Matrix
open scoped commutatorElement
variable {n : ℕ} {K : Type*} [Field K]

public theorem _root_.CFSG.StandardType.HypSixTypeA.transvection_mul_self [CharP K 2] {i j : Fin n} (hij : i ≠ j) (c : K) :
    SpecialLinearGroup.transvection hij c * SpecialLinearGroup.transvection hij c = 1 := by
  rw [← Matrix.SpecialLinearGroup.transvection_add, CharTwo.add_self_eq_zero,
    Matrix.SpecialLinearGroup.transvection_coeff_zero]

end CFSG.SeitzReduction.LinearPilot.InvPlacement
