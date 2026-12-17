module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84F1Wr
public import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.Shared.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84F1Defs
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_4

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G] [Finite G]

section TData

variable {t : G} {E T T1 T2 V1 V2 F1 F2 : Subgroup G}

private lemma sec8t84_V2_isElemAb2 (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    IsElemAb2 V2 4 := by
  have hcard : Nat.card V2 = 2 ^ 4 := by
    rw [D.V2_eq, Subgroup.card_map_of_injective (MulAut.conj t).injective, D.mod1.V_e16.2]
  refine ⟨?_, hcard⟩
  rw [D.V2_eq]
  exact D.mod1.V_e16.1.map (MulAut.conj t).toMonoidHom

private lemma sec8t84_sup_factors (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2)
    {A1 B1 A2 B2 : Subgroup G} (hA1 : A1 ≤ T1) (hB1 : B1 ≤ T1)
    (hA2 : A2 ≤ T2) (hB2 : B2 ≤ T2) (h : A1 ⊔ A2 = B1 ⊔ B2) :
    A1 = B1 ∧ A2 = B2 := by
  have hleft : ∀ {A B C D' : Subgroup G}, A ≤ T1 → B ≤ T1 → C ≤ T2 → D' ≤ T2 →
      A ⊔ C = B ⊔ D' → A ≤ B := by
    intro A B C D' hA hB hC hD hsup x hx
    have hx' : x ∈ B ⊔ D' := hsup ▸ Subgroup.mem_sup_left hx
    obtain ⟨b, hb, d, hd, hbd⟩ := sec8t84_decomp D hB hD hx'
    have huniq := sec8t84_wr_unique D.wr (hA hx) (hB hb) T2.one_mem (hD hd)
      (by rw [mul_one, ← hbd])
    exact huniq.1.symm ▸ hb
  have hright : ∀ {A B C D' : Subgroup G}, A ≤ T1 → B ≤ T1 → C ≤ T2 → D' ≤ T2 →
      A ⊔ C = B ⊔ D' → C ≤ D' := by
    intro A B C D' hA hB hC hD hsup x hx
    have hx' : x ∈ B ⊔ D' := hsup ▸ Subgroup.mem_sup_right hx
    obtain ⟨b, hb, d, hd, hbd⟩ := sec8t84_decomp D hB hD hx'
    have huniq := sec8t84_wr_unique D.wr T1.one_mem (hB hb) (hC hx) (hD hd)
      (by rw [one_mul, ← hbd])
    exact huniq.2.symm ▸ hd
  exact ⟨le_antisymm (hleft hA1 hB1 hA2 hB2 h) (hleft hB1 hA1 hB2 hA2 h.symm),
    le_antisymm (hright hA1 hB1 hA2 hB2 h) (hright hB1 hA1 hB2 hA2 h.symm)⟩

theorem sec8t84_VF2_isElemAb2 (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    IsElemAb2 (V1 ⊔ F2) 8 := by
  have hF2 := sec8t84_F2_isElemAb2 D
  have hcomm : ∀ a ∈ V1, ∀ b ∈ F2, a * b = b * a :=
    fun a ha b hb => D.comm a (D.mod1.V_le ha) b (sec8t84g4_F2_le D hb)
  have hinf : V1 ⊓ F2 = ⊥ := by
    apply bot_unique
    rw [← D.inf]
    exact le_inf (inf_le_left.trans D.mod1.V_le) (inf_le_right.trans (sec8t84g4_F2_le D))
  refine ⟨?_, ?_⟩
  · exact D.mod1.V_e16.1.sup_of_commute hF2.1 hcomm
  · rw [card_sup_eq_mul hcomm hinf, D.mod1.V_e16.2, hF2.2]
    norm_num

theorem sec8t84_FV2_isElemAb2 (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    IsElemAb2 (F1 ⊔ V2) 8 := by
  have hV2 := sec8t84_V2_isElemAb2 D
  have hcomm : ∀ a ∈ F1, ∀ b ∈ V2, a * b = b * a :=
    fun a ha b hb => D.comm a (D.mod1.F_le ha) b (sec8t84g4_V2_le D hb)
  have hinf : F1 ⊓ V2 = ⊥ := by
    apply bot_unique
    rw [← D.inf]
    exact le_inf (inf_le_left.trans D.mod1.F_le) (inf_le_right.trans (sec8t84g4_V2_le D))
  refine ⟨?_, ?_⟩
  · exact D.mod1.F_e16.1.sup_of_commute hV2.1 hcomm
  · rw [card_sup_eq_mul hcomm hinf, D.mod1.F_e16.2, hV2.2]
    norm_num

theorem sec8t84_VF2_le_T (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : V1 ⊔ F2 ≤ T :=
  sup_le (D.mod1.V_le.trans (sec8t84_T1_le_T D))
    ((sec8t84g4_F2_le D).trans (sec8t84_T2_le_T D))

theorem sec8t84_FV2_le_T (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : F1 ⊔ V2 ≤ T :=
  sup_le (D.mod1.F_le.trans (sec8t84_T1_le_T D))
    ((sec8t84g4_V2_le D).trans (sec8t84_T2_le_T D))

theorem sec8t84_four_distinct (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    E ≠ V1 ⊔ F2 ∧ E ≠ F1 ⊔ V2 ∧ F1 ⊔ F2 ≠ V1 ⊔ F2 ∧ F1 ⊔ F2 ≠ F1 ⊔ V2 ∧
      V1 ⊔ F2 ≠ F1 ⊔ V2 := by
  have hV2F2 : V2 ≠ F2 := by
    intro h
    apply D.mod1.F_ne
    calc F1 = F2.map (MulAut.conj t).toMonoidHom := (sec8t84_F2_map_conj_t D).symm
      _ = V2.map (MulAut.conj t).toMonoidHom := by rw [h]
      _ = (V1.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t).toMonoidHom := by
            rw [D.V2_eq]
      _ = V1 := sec8t84_map_conj_inv D V1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : V1 ⊔ V2 = V1 ⊔ F2 := by rw [← D.E_eq]; exact h
    exact hV2F2 (sec8t84_sup_factors D D.mod1.V_le D.mod1.V_le (sec8t84g4_V2_le D)
      (sec8t84g4_F2_le D) h').2
  · intro h
    have h' : V1 ⊔ V2 = F1 ⊔ V2 := by rw [← D.E_eq]; exact h
    exact D.mod1.F_ne (sec8t84_sup_factors D D.mod1.V_le D.mod1.F_le
      (sec8t84g4_V2_le D) (sec8t84g4_V2_le D) h').1.symm
  · intro h
    exact D.mod1.F_ne (sec8t84_sup_factors D D.mod1.F_le D.mod1.V_le
      (sec8t84g4_F2_le D) (sec8t84g4_F2_le D) h).1
  · intro h
    exact hV2F2 (sec8t84_sup_factors D D.mod1.F_le D.mod1.F_le
      (sec8t84g4_F2_le D) (sec8t84g4_V2_le D) h).2.symm
  · intro h
    exact D.mod1.F_ne (sec8t84_sup_factors D D.mod1.V_le D.mod1.F_le
      (sec8t84g4_F2_le D) (sec8t84g4_V2_le D) h).1.symm

theorem sec8t84_VF2_conj (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (V1 ⊔ F2).map (MulAut.conj t).toMonoidHom = F1 ⊔ V2 := by
  rw [Subgroup.map_sup, ← D.V2_eq, sec8t84_F2_map_conj_t D]
  exact sup_comm V2 F1

theorem sec8t84_FV2_conj (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (F1 ⊔ V2).map (MulAut.conj t).toMonoidHom = V1 ⊔ F2 := by
  rw [Subgroup.map_sup, D.F2_eq.symm, D.V2_eq, sec8t84_map_conj_inv D V1]
  exact sup_comm F2 V1

end TData

end CFSG.OddStandard.SmallF3.Omega
