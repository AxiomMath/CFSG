module

public import CFSG.Models
import CFSG.Models.Blueprint

namespace CFSG.HardMathSupport.Timmesfeld.FieldBonus
open CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.Models
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial

public theorem statedClassicalModel_of_lieModel {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ}
    (ht : t = .PSL ∨ t = .PSU ∨ t = .PSp ∨ t = .POmegaOdd ∨ t = .POmegaPlus ∨
      t = .POmegaMinus) (hm : LieModel X t n p f) : StatedClassicalModel X t n p f :=
  CFSG.Models.LieModel.statedClassicalModel hm
    (by rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

end CFSG.HardMathSupport.Timmesfeld.FieldBonus
