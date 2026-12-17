module

public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.CompletePartialOrder
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

namespace K421SpSLProof

theorem isSimpleGroup_sl2_charTwo_aux2 {F : Type} [Field F] [CharP F 2]
    (hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) :
    IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have := hsimple
  have hcenter := center_SL2_eq_bot' (F := F)
  let π : Matrix.SpecialLinearGroup (Fin 2) F →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
    QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  have hinj : Function.Injective π := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hmem : g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      (QuotientGroup.eq_one_iff (N := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) g).1 hg
    rw [hcenter, Subgroup.mem_bot] at hmem
    exact hmem
  exact (MulEquiv.ofBijective π ⟨hinj, QuotientGroup.mk'_surjective _⟩).isSimpleGroup

theorem sl2_card_ne_of_dvd_succ {F : Type} [Field F] [Finite F] {p : ℕ} (_hp : p.Prime)
    (hpF : p ∣ Nat.card F + 1) (h4 : 4 ≤ Nat.card F) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) ≠ p := by
  intro h
  rw [CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two F] at h
  have hle : p ≤ Nat.card F + 1 := Nat.le_of_dvd (by omega) hpF
  have hQ2 : 4 * Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  have h3 : 3 * Nat.card F ≤ Nat.card F ^ 2 - 1 := by omega
  have h5 : Nat.card F * (3 * Nat.card F) ≤ Nat.card F * (Nat.card F ^ 2 - 1) :=
    Nat.mul_le_mul le_rfl h3
  nlinarith

end K421SpSLProof

end CFSG.LocalAnalysis.RankThreeUC.S15
