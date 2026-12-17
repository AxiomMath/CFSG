module

public import CFSG.OddTranspositions.PartThree.Twelve.ElevenFiveAdjoin
public import CFSG.OddTranspositions.PartThree.Twelve.TenFiveMultQuad

namespace CFSG.OddTranspositions.PartThree

public lemma FiveAdjoin.a_ne_zero {k : ℕ} {ε π : Bool} (A : FiveAdjoin k ε π) : A.a ≠ 0 :=
  fun h => A.sign_a.1 (by rw [h]; simp [fiveForm])

end CFSG.OddTranspositions.PartThree
