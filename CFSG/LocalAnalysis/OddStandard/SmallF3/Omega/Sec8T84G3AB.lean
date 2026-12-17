module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84F1Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G] [Finite G] {t : G} {E T T1 T2 V1 V2 F1 F2 : Subgroup G}

theorem sec8t84g3a_prod_inf (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) {A A' B B' : Subgroup G}
    (hA : A ≤ T1) (hA' : A' ≤ T1) (hB : B ≤ T2) (hB' : B' ≤ T2) :
    (A ⊔ B) ⊓ (A' ⊔ B') = (A ⊓ A') ⊔ (B ⊓ B') := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_inf] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨a, ha, b, hb, hab⟩ := sec8t84_decomp D hA hB hx1
    obtain ⟨a', ha', b', hb', ha'b'⟩ := sec8t84_decomp D hA' hB' hx2
    have hxab : a * b = a' * b' := by rw [hab, ha'b']
    obtain ⟨rfl, rfl⟩ := sec8t84_unique D (hA ha) (hA' ha') (hB hb) (hB' hb') hxab
    rw [← hab]
    exact Subgroup.mul_mem_sup (Subgroup.mem_inf.mpr ⟨ha, ha'⟩) (Subgroup.mem_inf.mpr ⟨hb, hb'⟩)
  · apply le_inf
    · exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
    · exact sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)

theorem sec8t84g3a_F2_ne_V2 (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : F2 ≠ V2 := by
  intro h
  apply D.mod1.F_ne
  calc F1 = F2.map (MulAut.conj t).toMonoidHom := (sec8t84_F2_map_conj_t D).symm
    _ = V2.map (MulAut.conj t).toMonoidHom := by rw [h]
    _ = (V1.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t).toMonoidHom := by rw [D.V2_eq]
    _ = V1 := sec8t84_map_conj_inv D V1

theorem sec8t84g3a_U_inf (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (V1 ⊔ F1) ⊓ (V2 ⊔ F2) = ⊥ := by
  have hA : V1 ⊔ F1 ≤ T1 := sup_le D.mod1.V_le D.mod1.F_le
  have hB' : V2 ⊔ F2 ≤ T2 := sup_le (sec8t84g4_V2_le D) (sec8t84g4_F2_le D)
  have h := sec8t84g3a_prod_inf D (A := V1 ⊔ F1) (A' := ⊥) (B := ⊥) (B' := V2 ⊔ F2)
    hA bot_le bot_le hB'
  simpa using h

theorem sec8t84g3a_U_card (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    Nat.card ↥(V1 ⊔ F1) = 64 ∧ Nat.card ↥(V2 ⊔ F2) = 64 := by
  refine ⟨D.mod1.J_card, ?_⟩
  have hmap : V2 ⊔ F2 = (V1 ⊔ F1).map (MulAut.conj t).toMonoidHom := by
    rw [Subgroup.map_sup, ← D.V2_eq, ← D.F2_eq]
  rw [hmap, Subgroup.card_map_of_injective (MulAut.conj t).injective, D.mod1.J_card]

theorem sec8t84g3a_U1_inf (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (V1 ⊔ F1) ⊓ E = V1 ∧ (V1 ⊔ F1) ⊓ (F1 ⊔ F2) = F1 ∧ (V1 ⊔ F1) ⊓ (V1 ⊔ F2) = V1 := by
  have hA : V1 ⊔ F1 ≤ T1 := sup_le D.mod1.V_le D.mod1.F_le
  refine ⟨?_, ?_, ?_⟩
  · have h := sec8t84g3a_prod_inf D (A := V1 ⊔ F1) (A' := V1) (B := ⊥) (B' := V2)
      hA D.mod1.V_le bot_le (sec8t84g4_V2_le D)
    rw [D.E_eq]
    simpa using h
  · have h := sec8t84g3a_prod_inf D (A := V1 ⊔ F1) (A' := F1) (B := ⊥) (B' := F2)
      hA D.mod1.F_le bot_le (sec8t84g4_F2_le D)
    simpa using h
  · have h := sec8t84g3a_prod_inf D (A := V1 ⊔ F1) (A' := V1) (B := ⊥) (B' := F2)
      hA D.mod1.V_le bot_le (sec8t84g4_F2_le D)
    simpa using h

theorem sec8t84g3a_U2_inf (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (V2 ⊔ F2) ⊓ E = V2 ∧ (V2 ⊔ F2) ⊓ (F1 ⊔ F2) = F2 ∧ (V2 ⊔ F2) ⊓ (F1 ⊔ V2) = V2 := by
  have hB : V2 ⊔ F2 ≤ T2 := sup_le (sec8t84g4_V2_le D) (sec8t84g4_F2_le D)
  refine ⟨?_, ?_, ?_⟩
  · have h := sec8t84g3a_prod_inf D (A := ⊥) (A' := V1) (B := V2 ⊔ F2) (B' := V2)
      bot_le D.mod1.V_le hB (sec8t84g4_V2_le D)
    rw [D.E_eq]
    simpa using h
  · have h := sec8t84g3a_prod_inf D (A := ⊥) (A' := F1) (B := V2 ⊔ F2) (B' := F2)
      bot_le D.mod1.F_le hB (sec8t84g4_F2_le D)
    simpa using h
  · have h := sec8t84g3a_prod_inf D (A := ⊥) (A' := F1) (B := V2 ⊔ F2) (B' := V2)
      bot_le D.mod1.F_le hB (sec8t84g4_V2_le D)
    simpa using h

end CFSG.OddStandard.SmallF3.Omega
