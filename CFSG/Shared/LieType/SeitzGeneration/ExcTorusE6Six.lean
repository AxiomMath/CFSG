module

public import CFSG.LieType.SeitzGeneration.ExcTorusRank
import CFSG.LieType.SeitzGeneration.ExcTorusE6Four
import CFSG.LieType.SeitzGeneration.ExcTorusE6Six

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.LieType.SeitzGeneration
open CFSG.Blueprint.Chevalley

public theorem rankLE2_E6_of_degCount_eq_two (K : Type) [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hcnt : degCount Tag.E6 (orderOf ((Nat.card K : ℕ) : ZMod p)) = 2) :
    RankLE2 p (adjointGroup Tag.E6 K) := by
  obtain ⟨e, he⟩ : ∃ e, orderOf ((Nat.card K : ℕ) : ZMod p) = e := ⟨_, rfl⟩
  rw [he] at hcnt
  rcases LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.degCount_E6_eq_two hcnt with rfl | rfl
  · exact (sylowTorus_E6_four K hp he).rankLE2 hp le_rfl
  · exact (sylowTorus_E6_six K hp he).rankLE2 hp le_rfl

end CFSG.HardMathSupport.Timmesfeld.CrossChar
