module

public import CFSG.Sporadic.ON.Simple

public section

namespace CFSG.Sporadic.ON

open CFSG.Blueprint

theorem fam_on_simplicity :
    Finite NativeSporadic.ON ∧ Nontrivial NativeSporadic.ON ∧
    IsSimpleGroup NativeSporadic.ON :=
  ⟨Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.ON.card_ON_eq]; norm_num), isSimpleGroup_ON.toNontrivial,
    isSimpleGroup_ON⟩

end CFSG.Sporadic.ON
