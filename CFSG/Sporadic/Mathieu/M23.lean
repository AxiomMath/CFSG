module

public import CFSG.Sporadic.M23.M23Simplicity
public import CFSG.Blueprint.NativeSporadic

public section

namespace CFSG.Sporadic.Mathieu

open CFSG.Blueprint

theorem m23_gen_a : (List.formPerm [0, 1] * List.formPerm [2, 3] * List.formPerm [6, 7] *
    List.formPerm [8, 9] * List.formPerm [12, 13] * List.formPerm [14, 15] *
    List.formPerm [18, 19] * List.formPerm [20, 21] : Equiv.Perm (Fin 23)) =
      CFSG.M23.M23Group.a := by
  decide

theorem m23_gen_b : (List.formPerm [0, 15, 10, 2] * List.formPerm [1, 8, 20, 11] *
    List.formPerm [3, 4, 7, 22] * List.formPerm [5, 21, 13, 17] * List.formPerm [12, 19] *
    List.formPerm [14, 16] : Equiv.Perm (Fin 23)) = CFSG.M23.M23Group.b := by
  decide

theorem nativeM23_eq : NativeSporadic.M23 = CFSG.M23.M23Group.M23Gen := by
  rw [NativeSporadic.M23, CFSG.M23.M23Group.M23Gen, m23_gen_a, m23_gen_b]

theorem fam_m23_simplicity :
    Finite NativeSporadic.M23 ∧ Nontrivial NativeSporadic.M23 ∧
    IsSimpleGroup NativeSporadic.M23 := by
  have h : IsSimpleGroup NativeSporadic.M23 := by
    rw [nativeM23_eq]
    exact CFSG.M23.M23Group.isSimpleGroup_H0
  exact ⟨inferInstance, h.toNontrivial, h⟩

end CFSG.Sporadic.Mathieu

end

namespace CFSG.ComponentClassification.RankTwoSporadic.M23

public theorem _root_.CFSG.Sporadic.Schreier.m23_card : Nat.card ↥Blueprint.NativeSporadic.M23 = 10200960 := by
  rw [CFSG.Sporadic.Mathieu.nativeM23_eq, Nat.card_eq_fintype_card]
  exact CFSG.M23.M23Group.card_M23

end CFSG.ComponentClassification.RankTwoSporadic.M23

namespace CFSG.Quasithin.T1521SCut
open CFSG.Blueprint

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecB.card_carrier_m23
    : Nat.card (NativeSporadic.Carrier .M23) = 10200960 := by
  show Nat.card ↥NativeSporadic.M23 = 10200960
  rw [CFSG.Sporadic.Mathieu.nativeM23_eq]
  exact (Nat.card_eq_fintype_card (α := CFSG.M23.M23Group.H0)).trans CFSG.M23.M23Group.card_M23

end CFSG.Quasithin.T1521SCut

namespace CFSG.ComponentClassification.RankTwoSporadic.M23
open Subgroup

public theorem m23_center_eq_bot : center ↥Blueprint.NativeSporadic.M23 = ⊥ := by
  have : IsSimpleGroup ↥Blueprint.NativeSporadic.M23 :=
    CFSG.Sporadic.Mathieu.fam_m23_simplicity.2.2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥Blueprint.NativeSporadic.M23) with
    h | h
  · exact h
  · exfalso
    let a : ↥Blueprint.NativeSporadic.M23 := ⟨_, subset_closure (Set.mem_insert _ _)⟩
    let b : ↥Blueprint.NativeSporadic.M23 :=
      ⟨_, subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    have ha : a ∈ center ↥Blueprint.NativeSporadic.M23 := h ▸ mem_top a
    have hab := congrArg (fun x : ↥Blueprint.NativeSporadic.M23 =>
      ((x : Equiv.Perm (Fin 23)) 0 : ℕ)) (mem_center_iff.mp ha b)
    revert hab
    decide

end CFSG.ComponentClassification.RankTwoSporadic.M23

namespace CFSG.RankThree.Asc83Table.M23
open CFSG.Blueprint
open Subgroup

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.Hering129C.not_twentySeven_dvd_M23 : ¬ 27 ∣ Nat.card NativeSporadic.M23 := by
  rw [Sporadic.Schreier.m23_card]
  decide

end CFSG.RankThree.Asc83Table.M23

namespace CFSG.EvenSporadicStandard.M23Std
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

public theorem center_eq_bot_of_isSporadic_M23
    {Y : Type} [Group Y] (hY : IsSporadic Y .M23) : center Y = ⊥ := by
  obtain ⟨e⟩ := hY
  have e' : Y ≃* NativeSporadic.M23 := e
  have hc := ComponentClassification.RankTwoSporadic.M23.m23_center_eq_bot
  refine eq_bot_iff.2 fun y hy => ?_
  have hmem : e' y ∈ center NativeSporadic.M23 := by
    rw [mem_center_iff] at hy ⊢
    intro g
    have h2 := congrArg e' (hy (e'.symm g))
    simpa using h2
  rw [hc, mem_bot] at hmem
  rw [mem_bot]
  exact e'.injective (hmem.trans (map_one e').symm)

end CFSG.EvenSporadicStandard.M23Std
