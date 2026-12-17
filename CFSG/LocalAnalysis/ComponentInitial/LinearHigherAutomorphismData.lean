module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBGraphAction
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearFlag

open Matrix Subgroup CFSG.ComponentClassification

variable (n : ℕ) (K : Type*) [Field K]

theorem map_scalars_eq (e : MulAut (SpecialLinearGroup (Fin n) K)) :
    (scalars n K).map (e : SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K) =
      scalars n K := by
  rw [scalars_eq_center]
  exact map_center_eq e

@[expose] def descendAut :
    MulAut (SpecialLinearGroup (Fin n) K) →* MulAut (projectiveSL n K) where
  toFun e := QuotientGroup.congr (scalars n K) (scalars n K) e (map_scalars_eq n K e)
  map_one' := by
    ext x
    obtain ⟨g, rfl⟩ := proj_surjective n K x
    rfl
  map_mul' e₁ e₂ := by
    ext x
    obtain ⟨g, rfl⟩ := proj_surjective n K x
    rfl

theorem descendAut_proj (e : MulAut (SpecialLinearGroup (Fin n) K))
    (g : SpecialLinearGroup (Fin n) K) : descendAut n K e (proj n K g) = proj n K (e g) :=
  QuotientGroup.congr_mk' _ _ _ (map_scalars_eq n K e) g

@[expose] def conjAut : GL (Fin n) K →* MulAut (projectiveSL n K) :=
  (descendAut n K).comp (CatalogueBHigherLinearAction.slConjugation n K)

@[expose] def fieldAut : (K ≃+* K) →* MulAut (projectiveSL n K) :=
  (descendAut n K).comp (CatalogueBHigherLinearField.slFieldAut (Fin n) K)

@[expose] def dualAut : MulAut (projectiveSL n K) :=
  descendAut n K (CatalogueBGraphForm.slGraphAut n K)

@[expose] def linearAutGroup : Subgroup (MulAut (projectiveSL n K)) :=
  closure (Set.range (conjAut n K))

@[expose] def semilinearAutGroup : Subgroup (MulAut (projectiveSL n K)) :=
  closure ((linearAutGroup n K : Set (MulAut (projectiveSL n K))) ∪ Set.range (fieldAut n K))

@[expose] def standardAutGroup : Subgroup (MulAut (projectiveSL n K)) :=
  closure ((semilinearAutGroup n K : Set (MulAut (projectiveSL n K))) ∪ {dualAut n K})

variable {n K}

theorem conjAut_proj (A : GL (Fin n) K) (g : SpecialLinearGroup (Fin n) K) :
    conjAut n K A (proj n K g) =
      proj n K (CatalogueBHigherLinearAction.slConjugation n K A g) :=
  descendAut_proj n K _ g

theorem coe_slConjugation (A : GL (Fin n) K) (g : SpecialLinearGroup (Fin n) K) :
    ((CatalogueBHigherLinearAction.slConjugation n K A g : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) =
      (A : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) *
        ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  CatalogueBHigherLinearAction.slConjugation_matrix n K A g

theorem fieldAut_proj (σ : K ≃+* K) (g : SpecialLinearGroup (Fin n) K) :
    fieldAut n K σ (proj n K g) = proj n K (SpecialLinearGroup.map σ.toRingHom g) :=
  descendAut_proj n K _ g

theorem dualAut_proj (g : SpecialLinearGroup (Fin n) K) :
    dualAut n K (proj n K g) = proj n K (g⁻¹).transpose :=
  descendAut_proj n K _ g

theorem conjAut_mem_linearAutGroup (A : GL (Fin n) K) : conjAut n K A ∈ linearAutGroup n K :=
  subset_closure ⟨A, rfl⟩

theorem linearAutGroup_le_semilinearAutGroup : linearAutGroup n K ≤ semilinearAutGroup n K :=
  fun _ h => subset_closure (Or.inl h)

theorem fieldAut_mem_semilinearAutGroup (σ : K ≃+* K) :
    fieldAut n K σ ∈ semilinearAutGroup n K :=
  subset_closure (Or.inr ⟨σ, rfl⟩)

theorem semilinearAutGroup_le_standardAutGroup :
    semilinearAutGroup n K ≤ standardAutGroup n K :=
  fun _ h => subset_closure (Or.inl h)

theorem dualAut_mem_standardAutGroup : dualAut n K ∈ standardAutGroup n K :=
  subset_closure (Or.inr rfl)

end LinearFlag

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.Quasithin.G11.P4GL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem scalars_trivial (n : ℕ) : scalars n (ZMod 2) = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro A ⟨c, -, hA⟩
  rw [Subgroup.mem_bot]
  have hc : c = 1 := Subsingleton.elim c 1
  ext i j
  rw [hA, hc]
  simp

end CFSG.Quasithin.G11.P4GL

namespace CFSG.EvenSmallLie.UnitarySix.YamadaInputs
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups
variable {n : ℕ} {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem _root_.CFSG.SeitzReduction.F4Pilot.graphTorus_descendAut_conj (g : SL(n, F)) :
    descendAut n F (MulAut.conj g) = MulAut.conj (proj n F g) := by
  ext x
  obtain ⟨y, rfl⟩ := proj_surjective n F x
  rw [descendAut_proj, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

end CFSG.EvenSmallLie.UnitarySix.YamadaInputs

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.OrdPL
open Matrix
open Subgroup
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K] {n : ℕ}

omit [Finite K] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm1.Ln.conjAut_scalar' (u : Kˣ) : conjAut n K (GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  have hc : GeneralLinearGroup.scalar (Fin n) u ∈ Subgroup.center (GL (Fin n) K) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u, rfl⟩
  refine MulEquiv.ext fun x => ?_
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  rw [conjAut_proj, MulAut.one_apply]
  congr 1
  apply Subtype.ext
  have hcomm := Subgroup.mem_center_iff.mp hc (SpecialLinearGroup.toGL g)
  rw [coe_slConjugation, ← SpecialLinearGroup.coe_GL_coe_matrix g, ← Units.val_mul,
    ← Units.val_mul, ← hcomm, mul_inv_cancel_right]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.OrdPL

namespace CFSG.ClassicalInvolution.Q3.TL4.E1521
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups
set_option autoImplicit false
variable {F : Type} [Field F]

public theorem _root_.CFSG.HardMathSupport.Lang.UnitaryAutomorphisms.fixed_conjAut_of_commute {n : ℕ} (A : GL (Fin n) F) (g : SL(n, F))
    (h : (A : Matrix (Fin n) (Fin n) F) * g = g * A) : conjAut n F A (proj n F g) = proj n F g := by
  rw [conjAut_proj]
  congr 1
  apply Subtype.ext
  rw [coe_slConjugation, h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one]

end CFSG.ClassicalInvolution.Q3.TL4.E1521

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

public theorem kaL5B3_fix_scalar {n : ℕ} (A : GL (Fin n) F) (g : SL(n, F))
    (h : conjAut n F A (proj n F g) = proj n F g) :
    ∃ μ : F, (g : Matrix (Fin n) (Fin n) F) =
      μ • (A.val * (g : Matrix (Fin n) (Fin n) F) * A⁻¹.val) := by
  rw [conjAut_proj, proj_eq_proj_iff] at h
  obtain ⟨c, -, hc⟩ := mem_scalars.1 h
  refine ⟨(c : F), ?_⟩
  set S := ComponentClassification.CatalogueBHigherLinearAction.slConjugation n F A g with hS
  have hSmat : (S : Matrix (Fin n) (Fin n) F) =
      A.val * (g : Matrix (Fin n) (Fin n) F) * A⁻¹.val := by
    rw [hS, coe_slConjugation]
  have hscal : (Matrix.scalar (Fin n) (c : F) : Matrix (Fin n) (Fin n) F) = (c : F) • 1 := by
    rw [smul_one_eq_diagonal, Matrix.scalar_apply]
  calc (g : Matrix (Fin n) (Fin n) F) = ((S * (S⁻¹ * g) : SL(n, F)) : Matrix (Fin n) (Fin n) F) :=
        congrArg Subtype.val (mul_inv_cancel_left S g).symm
    _ = (S : Matrix (Fin n) (Fin n) F) * ((S⁻¹ * g : SL(n, F)) : Matrix (Fin n) (Fin n) F) :=
        Matrix.SpecialLinearGroup.coe_mul _ _
    _ = _ := by rw [hc, hscal, hSmat, Matrix.mul_smul, Matrix.mul_one]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.Quasithin.B5.Ln
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped Matrix
variable {n : ℕ}

public theorem scalars_zmod_two_eq_bot : scalars n (ZMod 2) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨c, -, hc⟩ := hA
  have hc1 : (c : ZMod 2) = 1 := by
    have : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
    exact this c
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [hc, hc1]
  simp

end CFSG.Quasithin.B5.Ln

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {n : ℕ} {K : Type*} [Field K]

public theorem odd_card_scalars [Finite K] [CharP K 2] : Odd (Nat.card (scalars n K)) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := scalars n K) 2 h2
  obtain ⟨c, -, hgc⟩ := g.2
  have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
  have hg1 : g = 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact Subtype.ext (Subtype.ext (Matrix.ext fun i _ => i.elim0))
    · have : NeZero n := ⟨hn.ne'⟩
      have hc2 : (c : K) ^ 2 = 1 := by
        have h := congrArg (fun y : scalars n K =>
          ((y : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) 0 0) hg2
        change ((g : Matrix.SpecialLinearGroup (Fin n) K) ^ 2).val 0 0 =
          (1 : Matrix (Fin n) (Fin n) K) 0 0 at h
        rw [Matrix.SpecialLinearGroup.coe_pow, hgc, ← map_pow, Matrix.scalar_apply,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
        exact h
      have hc1 : (c : K) = 1 := by
        have h := sub_pow_char (p := 2) (c : K) 1
        rw [hc2, one_pow, sub_self] at h
        exact sub_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h)
      apply Subtype.ext
      apply Subtype.ext
      change (g : Matrix.SpecialLinearGroup (Fin n) K).val = 1
      rw [hgc, hc1, map_one]
  rw [hg1, orderOf_one] at hg
  exact absurd hg (by norm_num)

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.LieType.SeitzGeneration
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {n : ℕ} {K : Type} [Field K]

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.l212in_conjAut_toGL (X : SpecialLinearGroup (Fin n) K) :
    conjAut n K (SpecialLinearGroup.toGL X) = MulAut.conj (proj n K X) := by
  ext y
  obtain ⟨Y, rfl⟩ := proj_surjective n K y
  rw [conjAut_proj, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply SpecialLinearGroup.toGL_injective
  rw [CFSG.ComponentClassification.CatalogueBHigherLinearAction.toGL_slConjugation, map_mul,
    map_mul, map_inv]

end CFSG.LieType.SeitzGeneration

namespace CFSG.Quasithin.G11.P4GL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem fieldAut_trivial (n : ℕ) (σ : ZMod 2 ≃+* ZMod 2) : fieldAut n (ZMod 2) σ = 1 := by
  refine MulEquiv.ext fun x => ?_
  obtain ⟨g, rfl⟩ := proj_surjective n (ZMod 2) x
  rw [fieldAut_proj]
  have hσ : σ.toRingHom = RingHom.id _ := Subsingleton.elim _ _
  have hmap : Matrix.SpecialLinearGroup.map (RingHom.id (ZMod 2)) g = g := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rfl
  rw [hσ, hmap]
  rfl

end CFSG.Quasithin.G11.P4GL

namespace CFSG.SeitzReduction.LinearPilot
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification
open scoped commutatorElement
variable {n : ℕ} {K : Type*} [Field K]

public theorem std_eq_descendAut (A : GL (Fin n) K) (ρ : K ≃+* K) (ε : ℕ) :
    conjAut n K A * fieldAut n K ρ * dualAut n K ^ ε =
      descendAut n K (CatalogueBHigherLinearAction.slConjugation n K A *
        CatalogueBHigherLinearField.slFieldAut (Fin n) K ρ *
          CatalogueBGraphForm.slGraphAut n K ^ ε) := by
  simp only [LinearFlag.conjAut, LinearFlag.fieldAut, LinearFlag.dualAut, map_mul, map_pow,
    MonoidHom.comp_apply]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.QuasithinUnique.Setup.Family
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification
variable {K : Type} [Field K]

public theorem _root_.CFSG.ASVolI.burnsideF447_conjAut_scalar (c : Kˣ) : conjAut 3 K (GeneralLinearGroup.scalar (Fin 3) c) = 1 := by
  unfold conjAut
  rw [MonoidHom.comp_apply, CatalogueBHigherLinearAction.slConjugation_scalar, map_one]

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification.CatalogueBHigherLinearAction (slConjugation)
variable {K : Type} [Field K]

public theorem _root_.CFSG.Quasithin.H13.NQCat.CartanL3.slConjugation_of_mem_scalars (A : GL (Fin 3) K) {z : SpecialLinearGroup (Fin 3) K}
    (hz : z ∈ scalars 3 K) : slConjugation 3 K A z = z := by
  obtain ⟨c, -, hzc⟩ := mem_scalars.1 hz
  refine Subtype.ext ?_
  change ((slConjugation 3 K A z : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    (z : Matrix (Fin 3) (Fin 3) K)
  rw [coe_slConjugation, hzc]
  have h1 : (A : Matrix (Fin 3) (Fin 3) K) * ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h1]

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {k : Type} [Field k]

public theorem descend_conj (g : SpecialLinearGroup (Fin 3) k) :
    descendAut 3 k (MulAut.conj g) = MulAut.conj (proj 3 k g) := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective 3 k x
  rw [descendAut_proj]
  simp [MulAut.conj_apply, map_mul, map_inv]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320

namespace CFSG.Quasithin.H13.Ch4.KGSL3
open CFSG.Open hiding StatedSL
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification.CatalogueBHigherLinearAction
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem mul_eq_of_slConjugation {A : GL (Fin 3) F} {x y : SpecialLinearGroup (Fin 3) F}
    (h : slConjugation 3 F A x = y) :
    (A : Matrix (Fin 3) (Fin 3) F) * (x : Matrix (Fin 3) (Fin 3) F) =
      (y : Matrix (Fin 3) (Fin 3) F) * (A : Matrix (Fin 3) (Fin 3) F) := by
  rw [← h, coe_slConjugation,
    Matrix.mul_assoc ((A : Matrix (Fin 3) (Fin 3) F) * (x : Matrix (Fin 3) (Fin 3) F)),
    Units.inv_mul, Matrix.mul_one]

end CFSG.Quasithin.H13.Ch4.KGSL3

namespace CFSG.RankThree.PartOne.AUTSL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type*} [Field K]

public theorem scalars_eq_bot_of_charTwo [CharP K 2] : scalars 4 K = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨c, hc, hA⟩
  have hc1 : (c : K) = 1 := by
    have h4 : (c : K) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
    have h5 : ((c : K) - 1) ^ (2 ^ 2) = 0 := by
      rw [sub_pow_char_pow]
      simp [h4]
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h5)
  rw [Subgroup.mem_bot]
  refine Subtype.ext ?_
  rw [hA, hc1]
  simp

end CFSG.RankThree.PartOne.AUTSL

namespace CFSG.ClassicalInvolution.ModelFacts.Orth15.ChainL
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Liebeck155R1L3T150.std0_apply (A : GL (Fin 3) F) (σ : F ≃+* F) (g : SL(3, F)) :
    (conjAut 3 F A * fieldAut 3 F σ) (proj 3 F g) =
      proj 3 F (CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation 3 F A
        (Matrix.SpecialLinearGroup.map σ.toRingHom g)) := by
  show conjAut 3 F A (fieldAut 3 F σ (proj 3 F g)) = _
  rw [fieldAut_proj, conjAut_proj]

end CFSG.ClassicalInvolution.ModelFacts.Orth15.ChainL

namespace CFSG.ClassicalInvolution.ModelFacts.Orth15.ChainL
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Liebeck155R1L3T150.std1_apply (A : GL (Fin 3) F) (σ : F ≃+* F) (g : SL(3, F)) :
    (conjAut 3 F A * fieldAut 3 F σ * dualAut 3 F) (proj 3 F g) =
      proj 3 F (CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation 3 F A
        (Matrix.SpecialLinearGroup.map σ.toRingHom (g⁻¹).transpose)) := by
  show conjAut 3 F A (fieldAut 3 F σ (dualAut 3 F (proj 3 F g))) = _
  rw [dualAut_proj, fieldAut_proj, conjAut_proj]

end CFSG.ClassicalInvolution.ModelFacts.Orth15.ChainL

namespace CFSG.ClassicalInvolution.Q3.TL4.MF163.L3
open CFSG
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups commutatorElement
variable {K : Type} [Field K]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.L3Lin.conjAut_toGL_eq (g : SL(3, K)) :
    conjAut 3 K (SpecialLinearGroup.toGL g) = MulAut.conj (proj 3 K g) := by
  ext x
  obtain ⟨y, rfl⟩ := proj_surjective 3 K x
  rw [conjAut_proj, MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [coe_slConjugation]
  show (g : Matrix (Fin 3) (Fin 3) K) * (y : Matrix (Fin 3) (Fin 3) K) *
      ((g⁻¹ : SL(3, K)) : Matrix (Fin 3) (Fin 3) K) =
    ((g * y * g⁻¹ : SL(3, K)) : Matrix (Fin 3) (Fin 3) K)
  rfl

end CFSG.ClassicalInvolution.Q3.TL4.MF163.L3

namespace CFSG.Quasithin.G11.P4GL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem proj_inj (n : ℕ) : Function.Injective (proj n (ZMod 2)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_proj, scalars_trivial]

end CFSG.Quasithin.G11.P4GL

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Matrix
open Subgroup
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem linearAutGroup_three_eq_range : linearAutGroup 3 F = (conjAut 3 F).range := by
  unfold linearAutGroup
  rw [← MonoidHom.coe_range]
  exact Subgroup.closure_eq _

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.Quasithin.H13.L829NK.L3OutA
open Matrix
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification
variable {K : Type*} [Field K]

public theorem conjAut_toGL (d : SpecialLinearGroup (Fin 3) K) :
    conjAut 3 K (Matrix.SpecialLinearGroup.toGL d) = MulAut.conj (proj 3 K d) := by
  ext p
  obtain ⟨g, rfl⟩ := proj_surjective 3 K p
  have hc : CatalogueBHigherLinearAction.slConjugation 3 K (Matrix.SpecialLinearGroup.toGL d) g =
      d * g * d⁻¹ :=
    Matrix.SpecialLinearGroup.toGL_injective (by
      rw [CatalogueBHigherLinearAction.toGL_slConjugation, map_mul, map_mul, map_inv])
  rw [conjAut_proj, hc, map_mul, map_mul, map_inv, MulAut.conj_apply]

end CFSG.Quasithin.H13.L829NK.L3OutA

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.OrdPL
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K] {n : ℕ}

omit [Finite K] in
public theorem conj_proj_eq_conjAut (g : SpecialLinearGroup (Fin n) K) :
    MulAut.conj (proj n K g) = conjAut n K (SpecialLinearGroup.toGL g) := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective n K x
  rw [MulAut.conj_apply, conjAut_proj, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  apply SpecialLinearGroup.toGL_injective
  rw [CFSG.ComponentClassification.CatalogueBHigherLinearAction.toGL_slConjugation, map_mul,
    map_mul, map_inv]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.OrdPL

namespace CFSG.GH74.KGroups.L3Eps
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups commutatorElement
open CFSG.ComponentClassification
variable {F : Type} [Field F]

public theorem slConj_toGL (A : GL (Fin 3) F) (g : SL(3, F)) :
    Matrix.SpecialLinearGroup.toGL (CatalogueBHigherLinearAction.slConjugation 3 F A g) =
      A * Matrix.SpecialLinearGroup.toGL g * A⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  exact coe_slConjugation A g

end CFSG.GH74.KGroups.L3Eps

namespace CFSG.Quasithin.G11.P4GL
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem descendAut_inj (n : ℕ) : Function.Injective (descendAut n (ZMod 2)) := by
  intro e e' h
  refine MulEquiv.ext fun g => ?_
  have := congrArg (fun φ : MulAut (projectiveSL n (ZMod 2)) => φ (proj n (ZMod 2) g)) h
  simp only [descendAut_proj] at this
  exact proj_inj n this

end CFSG.Quasithin.G11.P4GL

namespace CFSG.RankThree.PartTwo.Sec19.Step1919EndProof
open CFSG
open CFSG.LocalAnalysis.ComponentInitial

public theorem conjAut_scalar {n : ℕ} {K : Type} [Field K] (u : Kˣ) :
    LinearFlag.conjAut n K (Matrix.GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  have hc : Matrix.GeneralLinearGroup.scalar (Fin n) u ∈ Subgroup.center (GL (Fin n) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u, rfl⟩
  refine MulEquiv.ext fun x => ?_
  obtain ⟨g, rfl⟩ := LinearFlag.proj_surjective n K x
  rw [LinearFlag.conjAut_proj, MulAut.one_apply]
  congr 1
  apply Subtype.ext
  have hcomm := Subgroup.mem_center_iff.mp hc (Matrix.SpecialLinearGroup.toGL g)
  rw [LinearFlag.coe_slConjugation, ← Matrix.SpecialLinearGroup.coe_GL_coe_matrix g,
    ← Units.val_mul, ← Units.val_mul, ← hcomm, mul_inv_cancel_right]

end CFSG.RankThree.PartTwo.Sec19.Step1919EndProof
