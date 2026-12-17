module

public import CFSG.RankThree.PartTwo.Sec4.Statements
import CFSG.RankThree.PartTwo.Sec15.Item1424StepsProofCore
import CFSG.RankThree.PartTwo.Sec15.Item155w2ProofGrow

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.RankThree.PartTwo.Sec15

public theorem aschbacherSolvableCore_eq_bot_of_isoLThreePi_two {X : Type} [Group X] [Finite X]
    {n : ℕ} (hn : 1 ≤ n) (hX : Sec4.IsoLThreePi X 2 (3 * n)) :
    aschbacherSolvableCore 3 X = ⊥ := by
  have hs : IsSimpleGroup X := Proof1424Steps.isSimpleGroup_of_isoLThreePi_two (by omega) hX
  have h9 : 9 ∣ Nat.card X :=
    Proof155w2.nine_dvd_card_of_isLThreePi ⟨2, 3 * n, ⟨Nat.prime_two⟩, by omega, hX⟩
  rcases (aschbacherSolvableCore_normal 3 X).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    have h3 := (solvable_prime_complement_core_characterization (H := X) Nat.prime_three).2.2.1
    rw [h, Subgroup.card_top] at h3
    exact h3 (dvd_trans (by norm_num) h9)

end CFSG.RankThree.PartTwo.Sec15.Liebeck159
