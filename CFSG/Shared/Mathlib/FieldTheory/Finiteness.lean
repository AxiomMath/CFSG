module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness

namespace CFSG.Quasithin.H.SL3Rep
open Module

public theorem natCard_eq_two_pow (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] [Finite E] :
    Nat.card E = 2 ^ finrank (ZMod 2) E := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card]

end CFSG.Quasithin.H.SL3Rep

namespace CFSG.QuasithinUnique.ONan
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

public theorem natCard_space : Nat.card V = 2 ^ finrank (ZMod 2) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end CFSG.QuasithinUnique.ONan

namespace CFSG.Quasithin.H13.C1294

public theorem finrank_of_natCard {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] {n : ℕ}
    (h : Nat.card M = 2 ^ n) : Module.finrank (ZMod 2) M = n := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M)
  rw [Nat.card_zmod] at h1
  exact Nat.pow_right_injective le_rfl (h1.symm.trans h)

end CFSG.Quasithin.H13.C1294
