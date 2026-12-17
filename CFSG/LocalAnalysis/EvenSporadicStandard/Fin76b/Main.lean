module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HypOne.Aut
public import CFSG.Sporadic.SmallOddCore.J3Aut
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.EvenSporadicStandard.Fin76b

open Subgroup CFSG.Open CFSG.Blueprint CFSG.Blueprint.NativeSporadic
open CFSG.EvenSporadicStandard.Finkelstein77 (innAut)
open CFSG.Sporadic.Schreier (j3P j3PermEquiv card_j3P)
open CFSG.Sporadic.SmallOddCore (ctuc_j3_full_automorphism_permutation_model)

theorem index_dvd_two_of_mulEquiv {X Y : Type} [Group X] [Group Y] [Finite Y]
    (e : Y ≃* X) (hX : center X = ⊥) (hcard : Nat.card (MulAut X) = 2 * Nat.card X) :
    (innAut Y).index ∣ 2 := by
  have : Finite X := Finite.of_equiv Y e.toEquiv
  have hY : center Y = ⊥ := center_eq_bot_congr e.symm hX
  have hinj := conj_injective_of_center_bot hY
  have h1 : Nat.card (MulAut Y) = Nat.card (MulAut X) := Nat.card_congr (MulAut.congr e).toEquiv
  have h2 : Nat.card Y = Nat.card X := Nat.card_congr e.toEquiv
  exact HypOne.index_dvd_two_of_card_le hinj (by omega)

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

end CFSG.EvenSporadicStandard.Fin76b
