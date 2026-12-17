module

public import CFSG.CGT.PushingUpLit.CGT6.Props
import CFSG.Quasithin.EmptyFaithful.GoldschmidtX1512DeltaA

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin
open CFSG.CGT.PushingUpLit
open scoped commutatorElement

public theorem card_models_sixteen :
    Nat.card (Multiplicative (Fin 2 → Fq 2)) = 16 ∧ Nat.card ↥(G6.coreMod 5) = 16 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin 2 → Fq 2) ≃ _), Nat.card_fun,
      GaloisField.card 2 2 (by norm_num)]
    simp
  · rw [Quasithin.X1512.card_coreMod (Or.inr rfl)]
    norm_num

end CFSG.CGT.PushingUpLit.CGT6
