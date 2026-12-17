module

public import CFSG.RankThree.PartTwo.Sec15.Item15Res4ProofDefs
import CFSG.RankThree.PartTwo.Sec14.Item1417
import CFSG.RankThree.PartTwo.Sec4.Sporadic.Item415

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck1515
open CFSG.RankThree.PartTwo.Sec14
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G]

public theorem isZCentral_of_isThreeCentralIn
    {L : Subgroup G}
    (hJ : Nonempty (↥L ⧸ aschbacherSolvableCore 3 ↥L ≃* CFSG.Blueprint.NativeSporadic.J2))
    {d : G} (hd1 : d ≠ 1) (hd : IsThreeCentralIn L d) : IsZCentral L d := by
  have h415 : Sec4.Item4_15 := Sec4.Sporadic.rank3II_4_15
  obtain ⟨hdL, S, hS1, hS2⟩ := hd
  obtain ⟨-, -, hθ3, -⟩ :=
    solvable_prime_complement_core_characterization (H := ↥L) Nat.prime_three
  obtain ⟨hSy, hZ⟩ := center_sylow_eq_zpowers_of_quot_j2 h415 hθ3 hJ hdL hd1 S hS1 hS2
  exact ⟨_, hSy, hZ⟩

end CFSG.RankThree.PartTwo.Sec15.Liebeck1515
