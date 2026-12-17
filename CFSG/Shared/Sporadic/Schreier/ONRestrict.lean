module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Prod
import CFSG.Mathlib.Algebra.CharP.Two
import CFSG.Sporadic.Schreier.ONRestrict

namespace CFSG.ONSchreier

public theorem sum_filter_length (m₁ m₂ : ℕ) (p : ℕ → ℕ → Bool) :
    ((List.range m₁).map fun a => ((List.range m₂).filter (p a)).length).sum =
      ((Finset.range m₁ ×ˢ Finset.range m₂).filter fun x => p x.1 x.2 = true).card := by
  rw [onSeven_list_sum_range, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.card_filter]
  exact countBelowN_eq m₂ (p a)

end CFSG.ONSchreier
