module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.GroupTheory.AlternatingFive.SylowTwo
import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsL2)

public theorem wcgapsl_relIndex_normalizer_eq_five
    {Y : Type} [Group Y] [Finite Y] {L S : Subgroup Y} (hL2 : IsL2 ↥L 2)
    (hSL : S ≤ L) (hP : IsPGroup 2 (S.subgroupOf L))
    (hnd : ¬ 2 ∣ (S.subgroupOf L).index) :
    (L ⊓ normalizer (S : Set Y)).relIndex L = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := CFSG.LocalAnalysis.ComponentInitial.PSL2_four_alternating_five_model ↥L hL2
  have hB : (L ⊓ normalizer (S : Set Y)).subgroupOf L =
      Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L) := by
    rw [Subgroup.inf_subgroupOf_left, Subgroup.subgroupOf_normalizer_eq hSL]
  rw [Subgroup.relIndex, hB]
  have hmap : (Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L)).map
        e.toMonoidHom =
      Subgroup.normalizer (((S.subgroupOf L).map e.toMonoidHom :
        Subgroup (alternatingGroup (Fin 5))) : Set (alternatingGroup (Fin 5))) :=
    Subgroup.map_equiv_normalizer_eq (S.subgroupOf L) e
  have hstep : (Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L)).index =
      (Subgroup.normalizer (((S.subgroupOf L).map e.toMonoidHom :
        Subgroup (alternatingGroup (Fin 5))) : Set (alternatingGroup (Fin 5)))).index := by
    calc (Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L)).index
        = ((Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L)).map
            e.toMonoidHom).index :=
          (Subgroup.index_map_equiv
            (Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L)) e).symm
      _ = _ := by rw [hmap]
  rw [hstep]
  let P'' : Sylow 2 (alternatingGroup (Fin 5)) :=
    (hP.map e.toMonoidHom).toSylow (Subgroup.index_map_equiv (S.subgroupOf L) e ▸ hnd)
  have hcoe : (P'' : Subgroup (alternatingGroup (Fin 5))) =
      (S.subgroupOf L).map e.toMonoidHom := IsPGroup.toSylow_coe _ _
  have hstep2 : (Subgroup.normalizer (((S.subgroupOf L).map e.toMonoidHom :
        Subgroup (alternatingGroup (Fin 5))) : Set (alternatingGroup (Fin 5)))).index =
      (Subgroup.normalizer (P'' : Set (alternatingGroup (Fin 5)))).index :=
    congrArg (fun H : Subgroup (alternatingGroup (Fin 5)) =>
      (Subgroup.normalizer (H : Set (alternatingGroup (Fin 5)))).index) hcoe.symm
  rw [hstep2]
  have hcardN : Nat.card ↥(Subgroup.normalizer (P'' : Set (alternatingGroup (Fin 5)))) = 12 :=
    CFSG.GroupTheory.AlternatingFive.card_normalizer_sylow_two P''
  have hcardA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    norm_num
  have hmul := Subgroup.card_mul_index
    (Subgroup.normalizer (P'' : Set (alternatingGroup (Fin 5))))
  rw [hcardN, hcardA] at hmul
  omega

end CFSG.LocalAnalysis.WeakClosure81
