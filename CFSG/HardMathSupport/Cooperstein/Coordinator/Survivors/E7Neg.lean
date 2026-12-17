module

public import CFSG.LieType.Chevalley.WeylRoots
public import CFSG.Open.LocalVocabulary

set_option linter.unusedSectionVars false

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CoxeterSystem

@[expose] def e7W0Word : List (Fin Tag.E7.rank) :=
  (List.replicate 9 ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7))).flatten

theorem e7W0_single : ∀ i : Fin Tag.E7.rank,
    e7W0Word.foldr (reflect .E7) (Pi.single i 1) = -Pi.single i 1 := by
  decide +kernel

theorem exists_weyl_neg_E7 :
    ∃ w₁ : WeylGroup .E7, ∀ α : Fin Tag.E7.rank → ℤ, w₁ • α = -α :=
  ⟨_, CurtisExc.wordProd_smul_neg_of_single e7W0_single⟩

end CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors
