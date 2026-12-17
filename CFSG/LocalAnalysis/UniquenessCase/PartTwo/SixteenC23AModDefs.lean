module

public import CFSG.Quasithin.Background.FFC5Coh3

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.FFC

variable {V : Type} [CommGroup V]

structure C23ABlock (L : Subgroup (MulAut V)) (E Z : Subgroup V) : Prop where
  nat : Nonempty (NatQuot3 L E Z)
  perf : commSub E L = E
  fix : Z = E ⊓ fixV L

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
