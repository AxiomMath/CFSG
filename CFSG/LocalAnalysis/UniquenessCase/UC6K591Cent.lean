module

public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC6

open Subgroup CFSG.Open
open CFSG.Blueprint (LieModel)
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsSpor IsAlt)
open scoped MatrixGroups

theorem exists_noncomm_of_simple_of_even {X : Type*} [Group X] [Finite X] [IsSimpleGroup X]
    (h2 : 2 ∣ Nat.card X) (h3 : 2 < Nat.card X) : ∃ a b : X, a * b ≠ b * a := by
  by_contra! hcomm
  let : CommGroup X := { ‹Group X› with mul_comm := fun a b => hcomm a b }
  have hp : (Nat.card X).Prime := IsSimpleGroup.prime_card (α := X)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  omega

theorem centreless_of_isAlt_ten {X : Type} [Group X] (h : IsAlt X 10) : center X = ⊥ := by
  obtain ⟨e⟩ := h
  have : IsSimpleGroup (alternatingGroup (Fin 10)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup X := e.isSimpleGroup
  have : Finite X := Finite.of_equiv _ e.symm.toEquiv
  have hcard : Nat.card X = 1814400 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    norm_num [Nat.factorial]
  refine GorensteinWalter.Helpers.center_eq_bot_of_noncommutative (exists_noncomm_of_simple_of_even ?_ ?_) <;> rw [hcard] <;> norm_num

end CFSG.LocalAnalysis.UniquenessCase.UC6
