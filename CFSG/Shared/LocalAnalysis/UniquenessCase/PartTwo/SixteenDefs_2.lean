module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.Adapters.StatedSLPerfect
import CFSG.Models.PGLSimple

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16h_sl8_isSimpleGroup_of_isSLn_two {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : 2 ≤ m) (h : IsSLn X 2 m) : IsSimpleGroup X := by
  obtain ⟨K, hKf, hKfin, hKcard, ⟨e⟩⟩ := h
  let := hKf
  let := hKfin
  let : Fintype K := Fintype.ofFinite K
  have hK4 : 4 ≤ Nat.card K := by
    rw [hKcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hK2 : Nat.card K ≠ 2 := by omega
  have hK3 : Nat.card K ≠ 3 := by omega
  have hKeven : Fintype.card K % 2 = 0 := by
    rw [Fintype.card_eq_nat_card, hKcard]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hchar : ringChar K = 2 :=
    (FiniteField.even_card_iff_char_two (F := K)).mpr hKeven
  have : CharP K 2 := hchar ▸ ringChar.charP K
  have hbot : (StatedScalars (Fin 2) K).subgroupOf (StatedSL 2 K) = ⊥ :=
    CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSL_two_eq_bot
  let q : StatedProj (StatedSL 2 K) ≃* ↥(StatedSL 2 K) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have : IsSimpleGroup (StatedProj (StatedSL 2 K)) :=
    CFSG.Open.StatedAPI.isSimpleGroup_statedProj_statedSL K (d := 2) (by norm_num)
      (Or.inr hK2) (Or.inr hK3)
  have : IsSimpleGroup ↥(StatedSL 2 K) := q.symm.isSimpleGroup
  exact e.isSimpleGroup

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16h_isPerfect_of_isSLn_two {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : 2 ≤ m) (h : IsSLn X 2 m) : Group.IsPerfect X := by
  obtain ⟨K, hKf, hKfin, hKcard, ⟨e⟩⟩ := h
  let := hKf
  let := hKfin
  let : Fintype K := Fintype.ofFinite K
  have hK4 : 4 ≤ Nat.card K := by
    rw [hKcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have : Group.IsPerfect ↥(StatedSL 2 K) :=
    CFSG.Open.StatedAPI.isPerfect_statedSL_two_of_four_le_card hK4
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
