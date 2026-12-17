module

public import CFSG.Quasithin.Vol2.Ch11SecO7k
import CFSG.Adapters.StatedClassicalUnitaryOrders

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecE.C10KH

open CFSG.Open CFSG.Blueprint

theorem card_of_isSU35 {L : Type} [Group L] (h : IsSU3 5 L) : Nat.card L = 378000 := by
  rw [SecA.C11P9B.card_of_isSU3 h]
  norm_num

theorem not_isExt_of_odd_dvd {B : Type} [Group B] [Finite B] {a d : ℕ}
    (hB : Nat.card B = 2 ^ a * 15) (hd : Odd d) (h15 : ¬ d ∣ 15)
    {PV PY : ∀ (V : Type) [Group V], Prop} (hY : ∀ (Q : Type) [Group Q], PY Q → d ∣ Nat.card Q) :
    ¬ IsExt B PV PY := by
  rintro ⟨V, hVn, -, hQ⟩
  exact h15 (dvd_fifteen hd (hB ▸ (hY _ hQ).trans (Subgroup.card_quotient_dvd_card V)))

end CFSG.Quasithin.Vol2.Ch11.SecE.C10KH
