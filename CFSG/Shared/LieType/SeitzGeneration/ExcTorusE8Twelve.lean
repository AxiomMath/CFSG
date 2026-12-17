module

public import CFSG.LieType.SeitzGeneration.ExcTorusRank
import CFSG.LieType.SeitzGeneration.ExcTorusE8Eight
import CFSG.LieType.SeitzGeneration.ExcTorusE8Five
import CFSG.LieType.SeitzGeneration.ExcTorusE8Ten
import CFSG.LieType.SeitzGeneration.ExcTorusE8Twelve

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.LieType.SeitzGeneration
open CFSG.Blueprint.Chevalley

public theorem rankLE2_E8_of_degCount_eq_two (K : Type) [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hcnt : degCount Tag.E8 (orderOf ((Nat.card K : ℕ) : ZMod p)) = 2) :
    RankLE2 p (adjointGroup Tag.E8 K) := by
  obtain ⟨e, he⟩ : ∃ e, orderOf ((Nat.card K : ℕ) : ZMod p) = e := ⟨_, rfl⟩
  rw [he] at hcnt
  rcases LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.degCount_E8_eq_two hcnt with rfl | rfl | rfl | rfl
  · exact (sylowTorus_E8_five K hp he).rankLE2 hp le_rfl
  · exact (sylowTorus_E8_eight K hp he).rankLE2 hp le_rfl
  · exact (sylowTorus_E8_ten K hp he).rankLE2 hp le_rfl
  · exact (sylowTorus_E8_twelve K hp he).rankLE2 hp le_rfl

end CFSG.HardMathSupport.Timmesfeld.CrossChar
