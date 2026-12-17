module

public import CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter.PSLnPair
import CFSG.Mathlib.FieldTheory.PrimeField

public section

namespace CFSG.LieType.SeitzGeneration

open Matrix CFSG.RankThree.PartOne.CTP
open CFSG.ComponentClassification.CatalogueBHigherLinearAction (slConjugation)

theorem subfieldPairSLF2_holds :
    ∀ (K : Type) [Field K] [Finite K] (k : Subfield K) (p : ℕ), p.Prime → p ≠ 2 →
      Nat.card K = Nat.card k ^ p → Nat.card k = 2 → ∀ n : ℕ, 3 ≤ n → ∀ A : GL (Fin n) K,
        (slSub n k).map (slConjugation n K A).toMonoidHom ≠ slSub n k →
          Subgroup.closure ((slSub n k : Set (SpecialLinearGroup (Fin n) K)) ∪
            ((slSub n k).map (slConjugation n K A).toMonoidHom :
              Set (SpecialLinearGroup (Fin n) K))) = ⊤ := by
  intro K _ _ k p hp hp2 hK hk n hn A hne
  have : CharP K 2 := charP_two_of_subfield_card_two hk
  exact CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter.subfieldPairSL_two_gen
    k hp hK hp2 hn A hne

end CFSG.LieType.SeitzGeneration
