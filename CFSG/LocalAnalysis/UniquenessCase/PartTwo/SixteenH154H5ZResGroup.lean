module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5ZU

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W]

theorem s16h_H5_zcondGroup_of_world {W : Type} [CommGroup W] [Finite W]
    {A L : Subgroup (MulAut W)} {t : MulAut W} (_hc : s16h_H5Cfg A L t)
    (hW : s16h_L3World (autSub (A ⊓ Subgroup.normalizer (L : Set (MulAut W))) (commSub ⊤ L))
      (autSub L (commSub ⊤ L))) :
    s16h_ZCondGroup ↥(autSub (A ⊓ Subgroup.normalizer (L : Set (MulAut W)))
      (commSub ⊤ L ⊓ fixV L)) := by
  classical
  set N : Subgroup (MulAut W) := A ⊓ normalizer (L : Set (MulAut W)) with hN
  set U : Subgroup W := commSub ⊤ L with hU
  set Z : Subgroup W := commSub ⊤ L ⊓ fixV L with hZ
  have hNU : N ≤ stabSub U := by
    rw [hU]
    exact fun g hg => s16h_zresGroup_commSub_stab (L := L) (Subgroup.mem_inf.mp hg).2
  have hNZ : N ≤ stabSub Z := by
    rw [hZ]
    exact fun g hg => s16h_le_stabSub_commSub_fixV (L := L) (Subgroup.mem_inf.mp hg).2
  let gU : ↥N →* MulAut U := (resHom U).comp (Subgroup.inclusion hNU)
  have hgUrange : gU.range = autSub N U := by
    change ((resHom U).comp (Subgroup.inclusion hNU)).range = autSub N U
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    rfl
  let res : ↥N →* ↥(autSub N U) :=
    gU.codRestrict (autSub N U) fun n => hgUrange ▸ (show gU n ∈ gU.range from ⟨n, rfl⟩)
  have hres_surj : Function.Surjective res := by
    intro y
    have hy : (y : MulAut U) ∈ gU.range := by rw [hgUrange]; exact y.2
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, Subtype.ext hn⟩
  have hres_top : res.range = ⊤ := MonoidHom.range_eq_top.mpr hres_surj
  let gZ : ↥N →* MulAut Z := (resHom Z).comp (Subgroup.inclusion hNZ)
  have hgZrange : gZ.range = autSub N Z := by
    change ((resHom Z).comp (Subgroup.inclusion hNZ)).range = autSub N Z
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    rfl
  let κ : ↥N →* ↥(autSub N Z) :=
    gZ.codRestrict (autSub N Z) fun n => hgZrange ▸ (show gZ n ∈ gZ.range from ⟨n, rfl⟩)
  have hκ_surj : Function.Surjective κ := by
    intro y
    have hy : (y : MulAut Z) ∈ gZ.range := by rw [hgZrange]; exact y.2
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, Subtype.ext hn⟩
  obtain ⟨P, hP, ρ, hkerρ, hρ⟩ := s16h_L3World_group hW
  let := hP
  let ρ' : ↥N →* P := ρ.comp res
  have hρ'range : ρ'.range = ρ.range := by
    change (ρ.comp res).range = ρ.range
    rw [MonoidHom.range_comp, hres_top, Subgroup.map_top]
  have hρ' : s16h_ZCondGroup ↥ρ'.range := by
    rw [hρ'range]
    exact hρ
  have hker : ρ'.ker ≤ κ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    change ρ (res x) = 1 at hx
    have hLmem : (res x : MulAut U) ∈ autSub L U := hkerρ (res x) hx
    obtain ⟨g, hgL, hgres⟩ := mem_autSub.mp hLmem
    have htriv : ∀ z : Z, (x : MulAut W) (z : W) = (z : W) := by
      intro z
      have hzZ : (z : W) ∈ commSub ⊤ L ⊓ fixV L := z.2
      have hzU : (z : W) ∈ commSub ⊤ L := (Subgroup.mem_inf.mp hzZ).1
      have hzfix : (z : W) ∈ fixV L := (Subgroup.mem_inf.mp hzZ).2
      have hval : ((res x : MulAut U) ⟨(z : W), hzU⟩ : W) = (x : MulAut W) (z : W) := by
        change ((resHom U (Subgroup.inclusion hNU x)) ⟨(z : W), hzU⟩ : W) = _
        rw [resHom_apply]
        rfl
      have h1 : ((res x : MulAut U) ⟨(z : W), hzU⟩ : W) = (g : MulAut W) (z : W) := by
        rw [← hgres]
        exact resHom_apply U g ⟨(z : W), hzU⟩
      exact hval.symm.trans (h1.trans (mem_fixV.mp hzfix g hgL))
    have hgZx : gZ x = 1 := by
      ext z
      change ((resHom Z (Subgroup.inclusion hNZ x)) z : W) = (z : W)
      rw [resHom_apply]
      exact htriv z
    exact Subtype.ext hgZx
  exact s16h_zcondGroup_of_ker_le ρ' κ hκ_surj hker hρ'

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
