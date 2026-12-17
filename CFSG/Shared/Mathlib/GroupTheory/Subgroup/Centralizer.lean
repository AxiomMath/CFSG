module

public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem le_normalizer_of_commutator_le {H K N : Subgroup G} (hNK : N ≤ K) (h : ⁅H, K⁆ ≤ N) :
    H ≤ normalizer (K : Set G) := by
  have key : ∀ g ∈ H, ∀ k ∈ K, g * k * g⁻¹ ∈ K := fun g hg k hk => by
    rw [conj_eq_commutator_mul]
    exact mul_mem (hNK (h (commutator_mem_commutator hg hk))) hk
  intro g hg
  rw [mem_normalizer_iff]
  intro k
  refine ⟨key g hg k, fun hk => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hk
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.OddTranspositions.PartThree.Wong.SplitData
variable {G : Type} [Group G]

public theorem conj_mul_eq (a b x : G) : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by
  group

end CFSG.OddTranspositions.PartThree.Wong.SplitData

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155T

public theorem le_normalizer_inf_centralizer {Q : Type*} [Group Q] {W P : Subgroup Q}
    (hP : P ≤ Subgroup.normalizer (W : Set Q)) :
    P ≤ Subgroup.normalizer ((W ⊓ Subgroup.centralizer (W : Set Q) : Subgroup Q) : Set Q) :=
  le_normalizer_inf_of_le hP (seven_eight_core_mod_le_normalizer_centralizer hP)

end CFSG.RankThree.PartTwo.Sec15.Sylow155T

namespace CFSG.RankThree.GroupTheory.SteinbergBY
open CFSG
open scoped commutatorElement
variable {P : Type*} [Group P] [Finite P]

omit [Finite P] in
public theorem commutatorElement_pow_right_of_le_center (hc : commutator P ≤ Subgroup.center P)
    (x y : P) (n : ℕ) : ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    have hmem : ⁅x, y⁆ ∈ commutator P := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet x y)
    have hcen : ⁅x, y⁆ ∈ Subgroup.center P := hc hmem
    rw [pow_succ, commutatorElement_mul_right', ih, pow_succ]
    congr 1
    rw [Subgroup.mem_center_iff.mp hcen (y ^ n), mul_inv_cancel_right]

end CFSG.RankThree.GroupTheory.SteinbergBY
