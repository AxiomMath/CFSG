module

public import CFSG.RankThree.PartTwo.Sec14.Item14ListStatements
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.RankThree.PartTwo.KFacts.KS14Orders

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec14

public theorem res1340_not_isLThreeEpsAt {X : Type} [Group X]
    (hQ : Nonempty (X ≃* alternatingGroup (Fin 7)) ∨
      Nonempty (X ≃* CFSG.Blueprint.NativeSporadic.M22)) (p f : ℕ) [Fact p.Prime] :
    ¬ IsLThreeEpsAt X p f := by
  rcases res1340_card hQ with h | h
  · exact KFacts.KS14.not_isLThreeEpsAt_of_card h
      (KFacts.KS14.forall_of_forall_lt (by norm_num) (by norm_num) checkSL_a7)
      (KFacts.KS14.forall_of_forall_lt (by norm_num) (by norm_num) checkSU_a7) p f
  · exact KFacts.KS14.not_isLThreeEpsAt_of_card h
      (KFacts.KS14.forall_of_forall_lt (by norm_num) (by norm_num) KFacts.KS14.checkSL_m22)
      (KFacts.KS14.forall_of_forall_lt (by norm_num) (by norm_num) KFacts.KS14.checkSU_m22) p f

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1
