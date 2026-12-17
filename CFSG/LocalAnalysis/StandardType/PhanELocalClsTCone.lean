module

public import CFSG.LocalAnalysis.StandardType.PhanELocalClsT
public import CFSG.LocalAnalysis.StandardType.PhanELocalAdm
import CFSG.Shared.LocalAnalysis.StandardType.PhanELocalAdm
import CFSG.Shared.LocalAnalysis.StandardType.PhanELocalClsT

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE

open CFSG.Monster.B.Geometry Module

variable {K : Type} [Field K]

private theorem plh_bpt_of_adj (D : TData K) {a b : Submodule K (Fin 4 → K)}
    (hab : AdmAdj (AdmT D) a b) : BPt (a.map tailProj) := by
  obtain ⟨ha1, haV⟩ := plh_adm_point D hab
  exact ⟨plh_map_le_Vtail a, by rw [finrank_map_tailProj haV, ha1]⟩

private theorem plh_side_data (D : TData K) {a b t : Submodule K (Fin 4 → K)}
    (hab : AdmAdj (AdmT D) a b) (ht : BPt t)
    (hat : BAdj D (a.map tailProj) t) (hbt : BAdj D (b.map tailProj) t)
    (h3 : finrank K ↥(a.map tailProj ⊔ b.map tailProj ⊔ t) = 3) :
    AdmAdj (AdmT D) a t ∧ AdmAdj (AdmT D) b t ∧ AdmPlanar (AdmT D) a b t := by
  obtain ⟨-, haok', hbok'⟩ := plh_badj_of_adj D hab
  obtain ⟨habne, L₀, H₀, ha₀, hb₀⟩ := hab
  obtain ⟨haFlag, haAdm⟩ := ha₀
  obtain ⟨hbFlag, -⟩ := hb₀
  obtain ⟨ha1, -, -, -, hL₀H₀⟩ := haFlag
  obtain ⟨hb1, -, -, -, -⟩ := hbFlag
  obtain ⟨hH₀V, -⟩ := haAdm
  obtain ⟨hbt_ne', hbtok, hbtok'⟩ := hbt
  obtain ⟨hat_ne', hatok, hatok'⟩ := hat
  have htV : t ≤ Vtail := ht.1
  have ht1 : finrank K t = 1 := ht.2
  have hLV : L₀ ⊓ Vsub 4 1 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨hvL, hvV⟩ := Submodule.mem_inf.mp hv
    have : v ∈ H₀ ⊓ Vsub 4 1 := ⟨hL₀H₀ hvL, hvV⟩
    rw [hH₀V] at this
    simpa using this
  obtain ⟨hH3, hHV⟩ := plh_plane_finrank_inf ha1 hb1 ht1 habne htV h3
  have hL₁2 : finrank K ↥(a ⊔ b) = 2 := finrank_sup_of_ne_pts ha1 hb1 habne
  have hbt_ne : b ≠ t := by
    intro h
    exact hbt_ne' (by rw [h, map_tailProj_of_le htV])
  have hat_ne : a ≠ t := by
    intro h
    exact hat_ne' (by rw [h, map_tailProj_of_le htV])
  have hL₂2 : finrank K ↥(b ⊔ t) = 2 := finrank_sup_of_ne_pts hb1 ht1 hbt_ne
  have hL₃2 : finrank K ↥(t ⊔ a) = 2 := finrank_sup_of_ne_pts ht1 ha1 (Ne.symm hat_ne)
  have hL₂H : b ⊔ t ≤ a ⊔ b ⊔ t :=
    sup_le (le_trans le_sup_right le_sup_left) le_sup_right
  have hL₃H : t ⊔ a ≤ a ⊔ b ⊔ t :=
    sup_le le_sup_right (le_trans le_sup_left le_sup_left)
  have f1 : AdmCh (AdmT D) a (a ⊔ b) (a ⊔ b ⊔ t) :=
    plh_admCh_of D ha1 hL₁2 hH3 le_sup_left le_sup_left hHV (by
      rw [map_tailProj_sup]; exact haok')
  have f2 : AdmCh (AdmT D) b (a ⊔ b) (a ⊔ b ⊔ t) :=
    plh_admCh_of D hb1 hL₁2 hH3 le_sup_right le_sup_left hHV (by
      rw [map_tailProj_sup]; exact hbok')
  have f3 : AdmCh (AdmT D) b (b ⊔ t) (a ⊔ b ⊔ t) :=
    plh_admCh_of D hb1 hL₂2 hH3 le_sup_left hL₂H hHV (by
      rw [map_tailProj_sup, map_tailProj_of_le htV]; exact hbtok)
  have f4 : AdmCh (AdmT D) t (b ⊔ t) (a ⊔ b ⊔ t) :=
    plh_admCh_of D ht1 hL₂2 hH3 le_sup_right hL₂H hHV (by
      rw [map_tailProj_sup, map_tailProj_of_le htV]; exact hbtok')
  have f5 : AdmCh (AdmT D) t (t ⊔ a) (a ⊔ b ⊔ t) :=
    plh_admCh_of D ht1 hL₃2 hH3 le_sup_left hL₃H hHV (by
      rw [map_tailProj_sup, map_tailProj_of_le htV, sup_comm]
      exact hatok')
  have f6 : AdmCh (AdmT D) a (t ⊔ a) (a ⊔ b ⊔ t) :=
    plh_admCh_of D ha1 hL₃2 hH3 le_sup_right hL₃H hHV (by
      rw [map_tailProj_sup, map_tailProj_of_le htV, sup_comm]
      exact hatok)
  exact ⟨⟨hat_ne, t ⊔ a, a ⊔ b ⊔ t, f6, f5⟩, ⟨hbt_ne, b ⊔ t, a ⊔ b ⊔ t, f3, f4⟩,
    ⟨a ⊔ b ⊔ t, a ⊔ b, b ⊔ t, t ⊔ a, f1, f2, f3, f4, f5, f6⟩⟩

theorem clsT_coneTri (D : TData K) (h : TBase D) : AdmConeTri (AdmT D) := by
  intro x y z hxy hyz hzx
  have hx' : BPt (x.map tailProj) := plh_bpt_of_adj D hxy
  have hy' : BPt (y.map tailProj) := plh_bpt_of_adj D hyz
  have hz' : BPt (z.map tailProj) := plh_bpt_of_adj D hzx
  have hxy' : BAdj D (x.map tailProj) (y.map tailProj) := plh_badj_of_adj D hxy
  have hyz' : BAdj D (y.map tailProj) (z.map tailProj) := plh_badj_of_adj D hyz
  have hzx' : BAdj D (z.map tailProj) (x.map tailProj) := plh_badj_of_adj D hzx
  obtain ⟨t, ht, hxt, hyt, hzt, h3xy, h3yz, h3zx⟩ :=
    h.cone (x.map tailProj) (y.map tailProj) (z.map tailProj) hx' hy' hz' hxy' hyz' hzx'
  obtain ⟨hxt_adj, hyt_adj, hplan_xy⟩ := plh_side_data D hxy ht hxt hyt h3xy
  obtain ⟨hyt_adj', hzt_adj, hplan_yz⟩ := plh_side_data D hyz ht hyt hzt h3yz
  obtain ⟨hzt_adj', hxt_adj', hplan_zx⟩ := plh_side_data D hzx ht hzt hxt h3zx
  exact ⟨t, hxt_adj, hyt_adj, hzt_adj, hplan_xy, hplan_yz, hplan_zx⟩

end CFSG.ClassicalInvolution.Phan.PhanE

end
