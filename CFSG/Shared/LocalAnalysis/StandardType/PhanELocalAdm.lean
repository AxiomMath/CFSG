module

public import CFSG.LocalAnalysis.StandardType.PhanELocalAdm
public import CFSG.LocalAnalysis.StandardType.PhanELocalClsT

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public theorem plh_adm_point (D : TData K) {a b : Submodule K (Fin 4 → K)}
    (hab : AdmAdj (AdmT D) a b) : finrank K a = 1 ∧ a ⊓ Vsub 4 1 = ⊥ := by
  obtain ⟨-, L, H, ha, -⟩ := hab
  obtain ⟨haFlag, haAdm⟩ := ha
  obtain ⟨ha1, -, -, haL, hLH⟩ := haFlag
  obtain ⟨hHV, -⟩ := haAdm
  have hLV : L ⊓ Vsub 4 1 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨hvL, hvV⟩ := Submodule.mem_inf.mp hv
    have : v ∈ H ⊓ Vsub 4 1 := ⟨hLH hvL, hvV⟩
    rw [hHV] at this
    simpa using this
  refine ⟨ha1, ?_⟩
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  obtain ⟨hva, hvV⟩ := Submodule.mem_inf.mp hv
  have : v ∈ L ⊓ Vsub 4 1 := ⟨haL hva, hvV⟩
  rw [hLV] at this
  simpa using this

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public theorem plh_admCh_of (D : TData K) {p L H : Submodule K (Fin 4 → K)}
    (hp : finrank K p = 1) (hL : finrank K L = 2) (hH : finrank K H = 3)
    (hpL : p ≤ L) (hLH : L ≤ H) (hH1 : H ⊓ Vsub 4 1 = ⊥)
    (hok : D.okL (p.map tailProj) (L.map tailProj)) : AdmCh (AdmT D) p L H :=
  ⟨⟨hp, hL, hH, hpL, hLH⟩, hH1, hok⟩

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public theorem plh_badj_of_adj (D : TData K) {a b : Submodule K (Fin 4 → K)}
    (hab : AdmAdj (AdmT D) a b) : BAdj D (a.map tailProj) (b.map tailProj) := by
  obtain ⟨habne, L, H, ha, hb⟩ := hab
  obtain ⟨haFlag, haAdm⟩ := ha
  obtain ⟨hbFlag, hbAdm⟩ := hb
  obtain ⟨ha1, hL2, -, haL, hLH⟩ := haFlag
  obtain ⟨hb1, -, -, hbL, -⟩ := hbFlag
  obtain ⟨hHV, haok⟩ := haAdm
  obtain ⟨-, hbok⟩ := hbAdm
  have hLV : L ⊓ Vsub 4 1 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨hvL, hvV⟩ := Submodule.mem_inf.mp hv
    have : v ∈ H ⊓ Vsub 4 1 := ⟨hLH hvL, hvV⟩
    rw [hHV] at this
    simpa using this
  have hsup : a ⊔ b = L := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le haL hbL)
    rw [finrank_sup_of_ne_pts ha1 hb1 habne, hL2]
  have hne' : a.map tailProj ≠ b.map tailProj := by
    intro hmap
    exact habne (map_tailProj_inj hLV haL hbL hmap)
  have hsup' : a.map tailProj ⊔ b.map tailProj = L.map tailProj := by
    rw [← map_tailProj_sup, hsup]
  refine ⟨hne', ?_, ?_⟩
  · rw [hsup']; exact haok
  · rw [hsup']; exact hbok

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public lemma pld_base_of_flag {D : TData K} {p L H : Submodule K (Fin 4 → K)}
    (hh : AdmCh (AdmT D) p L H) :
    IsFlag p L H ∧ H ⊓ Vsub 4 1 = ⊥ ∧ BFl (p.map tailProj) (L.map tailProj) ∧
      D.okL (p.map tailProj) (L.map tailProj) := by
  obtain ⟨hflag, hH, hok⟩ := hh
  have hpV : p ⊓ Vsub 4 1 = ⊥ := by
    rw [eq_bot_iff]
    calc p ⊓ Vsub 4 1 ≤ H ⊓ Vsub 4 1 := inf_le_inf_right _ (hflag.pL.trans hflag.LH)
      _ = ⊥ := hH
  have hLV : L ⊓ Vsub 4 1 = ⊥ := by
    rw [eq_bot_iff]
    calc L ⊓ Vsub 4 1 ≤ H ⊓ Vsub 4 1 := inf_le_inf_right _ hflag.LH
      _ = ⊥ := hH
  refine ⟨hflag, hH, ⟨Submodule.map_mono hflag.pL, ?_, ?_, ?_⟩, hok⟩
  · rw [Submodule.map_le_iff_le_comap]
    intro v _
    exact tailProj_mem v
  · rw [finrank_map_tailProj hpV, hflag.p1]
  · rw [finrank_map_tailProj hLV, hflag.L2]

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG.ClassicalInvolution.Phan.PhanE
open Module
variable {K : Type} [Field K]

public lemma pld_lift {D : TData K} {u t : Submodule K (Fin 4 → K)}
    (hu1 : finrank K u = 1) (huV : u ⊓ Vsub 4 1 = ⊥) (ht : BPt t)
    (hb : BAdj D (u.map tailProj) t) : AdmAdj (AdmT D) u t := by
  obtain ⟨htne, hoku, hokt⟩ := hb
  obtain ⟨htV, ht1⟩ := ht
  have hu'1 : finrank K (u.map tailProj) = 1 := by
    rw [finrank_map_tailProj huV, hu1]
  have htmap : t.map tailProj = t := map_tailProj_of_le htV
  have hsupmap : (u ⊔ t).map tailProj = u.map tailProj ⊔ t := by
    rw [map_tailProj_sup, htmap]
  have hsup2 : finrank K ↥(u.map tailProj ⊔ t) = 2 :=
    finrank_sup_of_ne_pts hu'1 ht1 htne
  have hle2 : finrank K ↥(u ⊔ t) ≤ 2 := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq u t
    rw [hu1, ht1] at hd
    omega
  have hLfin : finrank K ↥(u ⊔ t) = 2 := by
    have hle : finrank K ((u ⊔ t).map tailProj) ≤ finrank K ↥(u ⊔ t) :=
      Submodule.finrank_map_le (tailProj (K := K)) (u ⊔ t)
    rw [hsupmap, hsup2] at hle
    omega
  have hLV : (u ⊔ t) ⊓ Vsub 4 1 = ⊥ := by
    have hdle : finrank K ↥(u ⊔ t) ≤ finrank K ((u ⊔ t).map tailProj) := by
      rw [hsupmap, hsup2, hLfin]
    have hdisj : Disjoint (u ⊔ t) (LinearMap.ker (tailProj (K := K))) :=
      Submodule.disjoint_ker_of_finrank_le (L := u ⊔ t) (tailProj (K := K)) hdle
    rw [ker_tailProj] at hdisj
    exact disjoint_iff.mp hdisj
  have hne : u ≠ t := by
    intro h
    exact htne (by rw [h, htmap])
  obtain ⟨H, hLH, hH3, hHV⟩ := exists_plane_avoiding hLfin hLV
  refine ⟨hne, u ⊔ t, H, ⟨⟨hu1, hLfin, hH3, le_sup_left, hLH⟩, ⟨hHV, ?_⟩⟩,
    ⟨⟨ht1, hLfin, hH3, le_sup_right, hLH⟩, ⟨hHV, ?_⟩⟩⟩
  · rw [hsupmap]; exact hoku
  · rw [hsupmap, htmap]; exact hokt

end CFSG.ClassicalInvolution.Phan.PhanE
