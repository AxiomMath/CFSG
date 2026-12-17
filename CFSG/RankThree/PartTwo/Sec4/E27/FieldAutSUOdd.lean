module

public import CFSG.LieType.SeitzGeneration.OuterSUData
public import CFSG.LieType.SeitzGeneration.SubfieldPairSUOddProof

public section

namespace CFSG.RankThree.PartTwo.Sec4.E27
open CFSG.LieType.SeitzGeneration

open Matrix CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
  CFSG.ClassicalGroups.UnitaryFlag CFSG.RankThree.Classical CFSG.RankThree.PartOne
  CFSG.RankThree.PartOne.KCUnitaryModel CFSG.LieType.Chevalley CFSG.RankThree.PartOne.CTP

variable {ℓ f n p : ℕ} {K : Type} [Field K]

section Data

variable {n : ℕ}


theorem fieldAutData_primeFormP_of_ne_two {ℓ f p n : ℕ} {K : Type}
    [Field K] (h : UnitaryFieldData ℓ f K) (hn3 : 3 ≤ n) (hne : ¬(n = 3 ∧ ℓ ^ f = 2))
    (hp : p.Prime) (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ) (hg : ¬ p ∣ Nat.gcd n (ℓ ^ f + 1))
    (hq : ∀ f₀, f = p * f₀ → ℓ ^ f₀ ≠ 2) : FieldAutData (primeFormP h (idGram K n)) p :=
  LieType.SeitzGeneration.fieldAutData_primeFormP_of_instance hn3 h
    (fun f₀ k h₀ hbar hf _ _ A hne' =>
      subfieldPairSUOdd_of_ne_two ℓ f f₀ K h k h₀ hbar p hp hp2 hf (hq f₀ hf) n hn3 A hne')
    hne hp hp2 hpℓ hg

end Data

end CFSG.RankThree.PartTwo.Sec4.E27
