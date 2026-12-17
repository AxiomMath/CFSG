module

public import CFSG.GH74.Generic.S1.SymBlocksLinDefs
import CFSG.CharacterTheory.Burnside
import CFSG.GH74.Generic.S1.SymBlocksLin
import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix

namespace CFSG.GH74.Generic.S1.Exo
open CFSG
open CFSG.GH74
open Subgroup
open scoped MatrixGroups

public theorem isSolvable_blkLin_of_card_three {F : Type} [Field F] [Finite F] (hF : Nat.card F = 3)
    {a b : Fin 4} (hab : a ≠ b) : Group.IsSolvable ↥(blkLin (F := F) a b) := by
  obtain ⟨e⟩ := blkLin_equiv (F := F) a b hab
  have hcard : Nat.card SL(2, F) = 2 ^ 3 * 3 ^ 1 := by
    rw [CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two F, hF]
    norm_num
  let _ : Fintype SL(2, F) := Fintype.ofFinite _
  have hsolv : Group.IsSolvable SL(2, F) :=
    CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
      Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card]; exact hcard)
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end CFSG.GH74.Generic.S1.Exo
