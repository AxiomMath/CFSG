module

public import CFSG.LieType.SeitzGeneration.ExcTorusRank
import CFSG.LieType.SeitzGeneration.ExcTorusE7Four

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.LieType.SeitzGeneration
open CFSG.Blueprint.Chevalley

public theorem rankLE2_E7_of_degCount_eq_two (K : Type) [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hcnt : degCount Tag.E7 (orderOf ((Nat.card K : ℕ) : ZMod p)) = 2) :
    RankLE2 p (adjointGroup Tag.E7 K) := by
  obtain ⟨e, he⟩ : ∃ e, orderOf ((Nat.card K : ℕ) : ZMod p) = e := ⟨_, rfl⟩
  rw [he] at hcnt
  obtain rfl := LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.degCount_E7_eq_two hcnt
  exact (sylowTorus_E7_four K hp he).rankLE2 hp le_rfl

end CFSG.HardMathSupport.Timmesfeld.CrossChar
