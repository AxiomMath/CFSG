module

public import CFSG.Quasithin.Recognition.RuTypeDefs
import CFSG.Mathlib.FieldTheory.Finite.Basic.BurnsideJ27J28StabLeComm

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_stab_le :
    ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), A.trace = 0 → ¬ (A * A = 0 ∨ A * A * A + A + 1 = 0) →
      Fintype.card {g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) // stAct g A = A} ≤ 6 := by
  intro A h1 h2
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun g => burnsideJ28_stAct_eq_iff g A)]
  exact burnsideJ27_j28_stab_le_comm A h1 h2

end CFSG.ASVolI
