module

public import CFSG.Blueprint.ChevalleyStrings
public import CFSG.Blueprint.ChevalleyParameterAddition
public import Certificates.Certificate113
public import Certificates.Certificate114

public section

namespace CFSG.Blueprint.Chevalley

theorem upTransport (τ : Tag) : UpTransport τ := by
  intro i α hα hne hne' k hk
  obtain ⟨-, -, htr⟩ := root_string_transport hα i hne hne'
  obtain ⟨h1, h2, h3, h4, h5⟩ := htr k (by omega) (by exact_mod_cast hk)
  exact ⟨h1, h2, h3, by omega, by omega⟩

theorem downTransport (τ : Tag) : DownTransport τ := by
  intro i α hα hne hne' k hk
  obtain ⟨-, -, htr⟩ := root_string_transport hα i hne hne'
  have hkk : α - (k : ℤ) • Pi.single i 1 = α + (-(k : ℤ)) • Pi.single i 1 := by
    rw [neg_smul, sub_eq_add_neg]
  obtain ⟨h1, h2, h3, h4, h5⟩ := htr (-(k : ℤ)) (by omega) (by omega)
  rw [hkk]
  exact ⟨h1, h2, h3, by omega, by omega⟩

theorem simple_root_parameter_addition_of_tag (τ : Tag) (R : Type*) [CommRing R]
    (i : Fin τ.rank) :
    (∀ c d : R, xOp τ R i c * xOp τ R i d = xOp τ R i (c + d)) ∧
      (∀ c d : R, yOp τ R i c * yOp τ R i d = yOp τ R i (c + d)) ∧
      xOp τ R i 0 = 1 ∧ yOp τ R i 0 = 1 ∧
      (∀ c : R, xOp τ R i c * xOp τ R i (-c) = 1 ∧ xOp τ R i (-c) * xOp τ R i c = 1) ∧
      (∀ c : R, yOp τ R i c * yOp τ R i (-c) = 1 ∧ yOp τ R i (-c) * yOp τ R i c = 1) ∧
      Function.Injective (xOp τ R i) ∧ Function.Injective (yOp τ R i) :=
  simple_root_parameter_addition τ R (upTransport τ) (downTransport τ) i

end CFSG.Blueprint.Chevalley

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem yOp_pow_eq (τ : Tag) {R : Type*} [CommRing R] (i : Fin τ.rank) (c : R) (n : ℕ) :
    yOp τ R i c ^ n = yOp τ R i (n * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, yOp_zero]
  | succ n ih => rw [pow_succ, ih, yOp_mul_yOp (downTransport τ), Nat.cast_succ, add_mul, one_mul]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem xOp_pow_eq (τ : Tag) {R : Type*} [CommRing R] (i : Fin τ.rank) (c : R) (n : ℕ) :
    xOp τ R i c ^ n = xOp τ R i (n * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, xOp_zero]
  | succ n ih => rw [pow_succ, ih, xOp_mul_xOp (upTransport τ), Nat.cast_succ, add_mul, one_mul]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem closure_pow_ringChar_adjointGroup (τ : Tag) (K : Type) [Field K] :
    Subgroup.closure {g : adjointGroup τ K | g ^ ringChar K = 1} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  have key : ∀ (x : ModGL τ K) (hx : x ∈ Subgroup.closure {g : ModGL τ K | ∃ (i : Fin τ.rank) (c : K),
      (g : Module.End K (RootModule τ K)) = xOp τ K i c ∨
        (g : Module.End K (RootModule τ K)) = yOp τ K i c}),
      (⟨x, hx⟩ : adjointGroup τ K) ∈ Subgroup.closure {g : adjointGroup τ K | g ^ ringChar K = 1} := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      refine Subgroup.subset_closure ?_
      show (⟨x, Subgroup.subset_closure hx⟩ : adjointGroup τ K) ^ ringChar K = 1
      apply Subtype.ext
      rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      obtain ⟨i, c, h | h⟩ := hx
      · rw [h, xOp_pow_eq, ringChar.Nat.cast_ringChar, zero_mul, xOp_zero]
      · rw [h, yOp_pow_eq, ringChar.Nat.cast_ringChar, zero_mul, yOp_zero]
    | one => exact one_mem _
    | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    | inv x _ ih => exact inv_mem ih
  exact key g hg

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
