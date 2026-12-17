module

public import CFSG.HardMathSupport.Foote.E27.LieTwo.OrthModel

public section

namespace CFSG.HardMathSupport.Foote.E27

open Matrix Subgroup CFSG.Assembly.LowTwoRank CFSG.Sporadic.He.Native

section Orth

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (e : ι ≃ Fin d)
  (Q : (ι → ZMod 2) → ZMod 2)

end Orth

end CFSG.HardMathSupport.Foote.E27
