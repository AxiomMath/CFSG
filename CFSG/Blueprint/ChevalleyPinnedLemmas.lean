module

public import CFSG.Blueprint.ChevalleyPinned
public import Certificates.Certificate113
public import Certificates.Certificate114

public noncomputable section

namespace CFSG.Blueprint.Chevalley

open scoped Nat

variable {τ : Tag} {R : Type*} [CommRing R]

theorem single_eq_single_iff {i j : Fin τ.rank} :
    (Pi.single i 1 : Fin τ.rank → ℤ) = Pi.single j 1 ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hij
  have := congrFun h i
  simp [Pi.single_eq_of_ne hij] at this

theorem pinnedData_single (i : Fin τ.rank) :
    pinnedData τ (Pi.single i 1) = (i, [], 1) := by
  have h : ∃ j, (Pi.single i 1 : Fin τ.rank → ℤ) = Pi.single j 1 := ⟨i, rfl⟩
  rw [pinnedData, dite_eq_left_of_eq_true (eq_true h), (single_eq_single_iff.1 h.choose_spec).symm]

theorem pinnedData_neg_single (i : Fin τ.rank) :
    pinnedData τ (-Pi.single i 1) = (i, [(i : ℕ)], -1) := by
  have h : ¬ ∃ j, (-Pi.single i 1 : Fin τ.rank → ℤ) = Pi.single j 1 :=
    fun ⟨j, hj⟩ => LieType.Steinberg.Adjoint.single_ne_neg_single_of j i hj.symm
  have h' : ∃ j, (-Pi.single i 1 : Fin τ.rank → ℤ) = -Pi.single j 1 := ⟨i, rfl⟩
  have hj : h'.choose = i := (single_eq_single_iff.1 (neg_injective h'.choose_spec)).symm
  rw [pinnedData, dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h'), hj]

theorem xUnit_add (i : Fin τ.rank) (c d : R) :
    xUnit τ R i (c + d) = xUnit τ R i c * xUnit τ R i d :=
  Units.ext (xOp_mul_xOp (upTransport τ) i c d).symm

theorem xUnit_zero (i : Fin τ.rank) : xUnit τ R i 0 = 1 :=
  Units.ext (xOp_zero i)

variable (τ R)

theorem pinnedX_add (α : Fin τ.rank → ℤ) (c d : R) :
    pinnedX τ R α (c + d) = pinnedX τ R α c * pinnedX τ R α d := by
  simp only [pinnedX, smul_add, xUnit_add]
  group

theorem pinnedX_zero (α : Fin τ.rank → ℤ) : pinnedX τ R α 0 = 1 := by
  simp [pinnedX, xUnit_zero]

theorem pinnedX_neg (α : Fin τ.rank → ℤ) (c : R) : (pinnedX τ R α c)⁻¹ = pinnedX τ R α (-c) := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pinnedX_add, neg_add_cancel, pinnedX_zero]

theorem pinnedX_injective (α : Fin τ.rank → ℤ) : Function.Injective (pinnedX τ R α) := by
  intro c d h
  have h' : xUnit τ R (pinnedData τ α).1 ((pinnedData τ α).2.2 • c) =
      xUnit τ R (pinnedData τ α).1 ((pinnedData τ α).2.2 • d) := by
    simpa [pinnedX] using h
  have h'' := xOp_injective (τ := τ) (R := R) _ (congrArg Units.val h')
  rcases pinnedSign_eq τ α with hε | hε <;> rw [hε] at h'' <;> simpa using h''

theorem pinnedX_single (i : Fin τ.rank) (c : R) : pinnedX τ R (Pi.single i 1) c = xUnit τ R i c := by
  simp [pinnedX, pinnedWeyl, pinnedData_single]

theorem pinnedX_neg_single (i : Fin τ.rank) (c : R) :
    pinnedX τ R (-Pi.single i 1) c = yUnit τ R i c := by
  have hidx : τ.idx (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  refine Units.ext ?_
  simp only [pinnedX, pinnedWeyl, pinnedData_neg_single, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
    hidx, Units.val_mul, neg_smul, one_smul]
  rw [coe_xUnit, weylElt_mul_xOp_mul_inv]
  simp [coe_yUnit]

theorem conj_smul_pinnedE (α : Fin τ.rank → ℤ) (e : R) :
    ((pinnedWeyl τ R α)⁻¹ : (Module.End R (RootModule τ R))ˣ).val * (e • pinnedE τ R α) *
        (pinnedWeyl τ R α).val = (e * (pinnedData τ α).2.2) • infE τ R (pinnedData τ α).1 := by
  simp only [pinnedE, smul_smul]
  rw [mul_smul_comm, smul_mul_assoc]
  simp [mul_assoc]

theorem smul_pinnedE_injective (α : Fin τ.rank → ℤ) :
    Function.Injective fun c : R => c • pinnedE τ R α := by
  intro c d h
  have h2 : (c * (pinnedData τ α).2.2) • infE τ R (pinnedData τ α).1 =
      (d * (pinnedData τ α).2.2) • infE τ R (pinnedData τ α).1 := by
    rw [← conj_smul_pinnedE, ← conj_smul_pinnedE]
    exact congrArg (fun A => ((pinnedWeyl τ R α)⁻¹ : (Module.End R (RootModule τ R))ˣ).val * A *
      (pinnedWeyl τ R α).val) h
  have h3 := congrArg (fun A : Module.End R (RootModule τ R) =>
    A (rootVec τ R (-Pi.single (pinnedData τ α).1 1)) (Sum.inl (pinnedData τ α).1)) h2
  simp [infE_rootVec_neg_single, hVec] at h3
  rcases pinnedSign_eq τ α with hε | hε <;> rw [hε] at h3 <;> simpa using h3

@[expose] def pinnedCoeff (α : Fin τ.rank → ℤ) (k : ℕ) : Module.End R (RootModule τ R) :=
  (((pinnedData τ α).2.2 ^ k : ℤ) : R) •
    ((pinnedWeyl τ R α : Module.End R (RootModule τ R)) * xCoeff τ R (pinnedData τ α).1 k *
      ((pinnedWeyl τ R α)⁻¹ : (Module.End R (RootModule τ R))ˣ))

theorem pinnedX_eq_sum (α : Fin τ.rank → ℤ) (c : R) :
    (pinnedX τ R α c : Module.End R (RootModule τ R)) =
      ∑ k ∈ Finset.range 4, c ^ k • pinnedCoeff τ R α k := by
  simp only [pinnedX, Units.val_mul, coe_xUnit, xOp_eq_sum_xCoeff, Finset.mul_sum,
    Finset.sum_mul, pinnedCoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_smul_comm, smul_mul_assoc, zsmul_eq_mul, mul_pow]
  push_cast
  ring_nf

theorem pinnedE_pow (α : Fin τ.rank → ℤ) (k : ℕ) :
    pinnedE τ R α ^ k = (k ! : R) • pinnedCoeff τ R α k := by
  simp only [pinnedE, pinnedCoeff, smul_pow, Units.conj_pow, infE_pow, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  push_cast
  ring_nf

theorem pinnedE_pow_four (α : Fin τ.rank → ℤ) : pinnedE τ R α ^ 4 = 0 := by
  rw [pinnedE_pow, pinnedCoeff, xCoeff_eq_zero _ (le_refl 4)]
  simp

theorem pinnedCoeff_zero (α : Fin τ.rank → ℤ) : pinnedCoeff τ R α 0 = 1 := by
  simp [pinnedCoeff, xCoeff_zero]

theorem pinnedCoeff_one (α : Fin τ.rank → ℤ) : pinnedCoeff τ R α 1 = pinnedE τ R α := by
  simp [pinnedCoeff, pinnedE, xCoeff_one]

theorem pinnedX_eq_sum_pow {R : Type*} [CommRing R] [Algebra ℚ R] (α : Fin τ.rank → ℤ) (c : R) :
    (pinnedX τ R α c : Module.End R (RootModule τ R)) =
      ∑ k ∈ Finset.range 4, ((k ! : ℚ)⁻¹ • c ^ k) • pinnedE τ R α ^ k := by
  rw [pinnedX_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pinnedE_pow, smul_smul]
  congr 1
  have h1 : c ^ k * (k ! : R) = ((k ! : ℚ)) • c ^ k := by
    rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),
    one_smul]

end CFSG.Blueprint.Chevalley

end

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem commute_same (γ : Fin Tag.G2.rank → ℤ) (s t : K) :
    Commute (pinnedX .G2 K γ s) (pinnedX .G2 K γ t) := by
  show pinnedX .G2 K γ s * pinnedX .G2 K γ t = pinnedX .G2 K γ t * pinnedX .G2 K γ s
  rw [← pinnedX_add .G2 K γ s t, ← pinnedX_add .G2 K γ t s, add_comm]

end CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport

namespace CFSG.QuasithinUnique.Lin2.D4Exam
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem d4_mul_self
    (α : Fin TwistTag.D4.tag.rank → ℤ) (x : K) :
    pinnedX TwistTag.D4.tag K α x * pinnedX TwistTag.D4.tag K α x = 1 := by
  rw [← pinnedX_add, ← two_mul, CharTwo.two_eq_zero, zero_mul, pinnedX_zero]

end CFSG.QuasithinUnique.Lin2.D4Exam

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Star2313InAux
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K]

public theorem pinnedX_one_sq [CharP K 2] (γ : Fin τ.rank → ℤ) : pinnedX τ K γ 1 ^ 2 = 1 := by
  have h2 : (1 : K) + 1 = 0 := by
    rw [← two_mul, mul_one]
    exact CharTwo.two_eq_zero
  rw [sq, ← pinnedX_add, h2, pinnedX_zero]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Star2313InAux

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Star2313InAux
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K]

public theorem pinnedX_one_ne_one (γ : Fin τ.rank → ℤ) : pinnedX τ K γ 1 ≠ 1 := by
  intro h
  rw [← pinnedX_zero τ K γ] at h
  exact one_ne_zero (pinnedX_injective τ K γ h)

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Star2313InAux

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K]

public theorem rootSpan_mono_of_subset {A B : Set (Fin τ.rank → ℤ)} (h : A ⊆ B) :
    rootSpan τ K A ≤ rootSpan τ K B :=
  iSup₂_le fun α hα => le_iSup₂_of_le α (h hα) le_rfl

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

namespace CFSG.SeitzReduction.EPilot
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem pinnedX_mul_self [CharP K 2] (v : Fin τ.rank → ℤ) :
    pinnedX τ K v 1 * pinnedX τ K v 1 = 1 := by
  rw [← pinnedX_add, CharTwo.add_self_eq_zero, pinnedX_zero]

end CFSG.SeitzReduction.EPilot

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD291DC
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
variable {τ : Tag} {K : Type} [Field K]

public theorem pinnedX_pow
    (α : Fin τ.rank → ℤ) (c : K) (n : ℕ) : pinnedX τ K α c ^ n = pinnedX τ K α (n • c) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, pinnedX_zero]
  | succ n ih => rw [pow_succ, ih, ← pinnedX_add, succ_nsmul]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD291DC
