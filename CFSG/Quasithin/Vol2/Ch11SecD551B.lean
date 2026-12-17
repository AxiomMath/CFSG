module

public import CFSG.Quasithin.Vol2.Ch11SecD551A
public import CFSG.Quasithin.Background.E3Prop
public import CFSG.Quasithin.Vol2.Ch11StatementsD

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecD

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G} {n : ℕ}

theorem ROf_le_T (h : Hyp11 G T L I n) (V₁ : Subgroup G) : ROf T L V₁ ≤ T :=
  F53Push.pCoreOf_le_of_sylow (isSylowTwoOf_of_quasithinIsSylowTwo h.fsu.sylow le_sup_right)

theorem le_M_of_sylow_R₁ (h1102 : Stmt11_0_2) (h1110 : Stmt11_1_0) (h1122 : Stmt11_2_2)
    (h : Hyp11 G T L I n) (hG2 : KindG2 L (fsuV T I) n) {V₁ : Subgroup G}
    (hV₁ : IsVi T L I n 1 V₁) {H₁ : Subgroup G} (hS : IsSylowIn 2 (ROf T L V₁) H₁)
    (hn1 : E1.nParam H₁ = 1) : H₁ ≤ Subgroup.normalizer (L : Set G) := by
  obtain ⟨V₂, hV₂, -⟩ := (h1110 G T L I n h).1 2 (by norm_num) (by norm_num)
  have h22 := h1122 G T L I n (2 * n) V₁ V₂ h hV₁ hV₂ (Or.inl ⟨hG2, rfl⟩)
  have hVel := SecA.isElemAbelian_fsuV h
  have hn := h.one_lt
  have hs : 0 + 1 < E3.sParam hVel := by
    rw [h22.2.2.2.1 hVel]
    omega
  obtain ⟨hW0, hNW0, -⟩ := h22.2.2.2.2.2.1 hG2
  have hC1 := h22.2.2.2.2.2.2 hG2
  have hWR : E3.wClos (fsuV T I) 0 T ≤ ROf T L V₁ :=
    hW0.trans (inf_centralizer_le_ROf h1102 h hV₁)
  have h19 := E3.e3_19 hVel hS (i := 0) hn1 hs
  rw [zero_add, wClos_zero_eq_of_le (ROf_le_T h V₁) hWR] at h19
  rw [← h19]
  exact sup_le (inf_le_right.trans hC1) (inf_le_right.trans hNW0)

end CFSG.Quasithin.Vol2.Ch11.SecD
