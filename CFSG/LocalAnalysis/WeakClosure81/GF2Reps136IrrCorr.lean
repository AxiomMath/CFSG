module

public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps136Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.Quasithin.Background.D2Basic

public section

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

open CFSG.Quasithin CFSG.Open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Blueprint (LieModel)
open scoped commutatorElement Pointwise Matrix

variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_commSub_sup (A B : Subgroup W) (X : Subgroup (MulAut W)) :
    commSub (A ⊔ B) X = commSub A X ⊔ commSub B X := by
  apply le_antisymm
  · rw [commSub, Subgroup.closure_le]
    rintro _ ⟨x, hx, w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hw
    have h1 : x (a * b) * (a * b)⁻¹ = (x a * a⁻¹) * (x b * b⁻¹) := by
      rw [map_mul, mul_inv_rev]
      calc x a * x b * (b⁻¹ * a⁻¹)
          = x a * x b * (a⁻¹ * b⁻¹) := by rw [mul_comm (b⁻¹) (a⁻¹)]
        _ = x a * (x b * (a⁻¹ * b⁻¹)) := by rw [mul_assoc]
        _ = x a * (a⁻¹ * (x b * b⁻¹)) := by
              rw [← mul_assoc (x b) (a⁻¹) (b⁻¹), mul_comm (x b) (a⁻¹), mul_assoc]
        _ = (x a * a⁻¹) * (x b * b⁻¹) := by rw [← mul_assoc]
    rw [h1]
    exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨x, hx, a, ha, rfl⟩)
      (Subgroup.subset_closure ⟨x, hx, b, hb, rfl⟩)
  · exact sup_le (commSub_mono le_sup_left le_rfl) (commSub_mono le_sup_right le_rfl)

omit [Finite W] in
private theorem w1369_inf_lt_iff_lt_sup {a b : Subgroup W} : a ⊓ b < b ↔ a < a ⊔ b := by
  constructor
  · intro h
    refine lt_of_le_of_ne le_sup_left fun hEq => ?_
    exact (ne_of_lt h) (inf_eq_right.mpr (hEq.symm ▸ le_sup_right))
  · intro h
    refine lt_of_le_of_ne inf_le_right fun hEq => ?_
    exact (ne_of_lt h) (sup_eq_left.mpr (inf_eq_right.mp hEq)).symm

omit [Finite W] in
private theorem w1369_isIrrOn_map_conj_iff (X : Subgroup (MulAut W)) (I N : Subgroup W)
    (g : MulAut W) :
    IsIrrOn (X.map (MulAut.conj g).toMonoidHom) (I.map g.toMonoidHom) (N.map g.toMonoidHom) ↔
      IsIrrOn X I N := by
  constructor
  · rintro ⟨hlt, hIstab, hNstab, hirr⟩
    refine ⟨(Subgroup.map_lt_map_iff_of_injective g.injective).mp hlt, ?_, ?_, ?_⟩
    · intro x hx u hu
      have hx' : g * x * g⁻¹ ∈ X.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
      have hu' : g u ∈ I.map g.toMonoidHom := ⟨u, hu, rfl⟩
      obtain ⟨w, hw, hw'⟩ := Subgroup.mem_map.mp (hIstab _ hx' _ hu')
      have hwu : w = x u := g.injective (by
        simpa [MulAut.conj_apply, MulAut.mul_apply] using hw')
      exact hwu ▸ hw
    · intro x hx u hu
      have hx' : g * x * g⁻¹ ∈ X.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
      have hu' : g u ∈ N.map g.toMonoidHom := ⟨u, hu, rfl⟩
      obtain ⟨w, hw, hw'⟩ := Subgroup.mem_map.mp (hNstab _ hx' _ hu')
      have hwu : w = x u := g.injective (by
        simpa [MulAut.conj_apply, MulAut.mul_apply] using hw')
      exact hwu ▸ hw
    · intro J hJstab hNJ hJI
      have hJ'stab : StableUnder (X.map (MulAut.conj g).toMonoidHom) (J.map g.toMonoidHom) := by
        intro x' hx' u' hu'
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hx'
        obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hu'
        exact Subgroup.mem_map.mpr ⟨x u, hJstab x hx u hu,
          by simp [MulAut.conj_apply, MulAut.mul_apply]⟩
      rcases hirr (J.map g.toMonoidHom) hJ'stab (Subgroup.map_mono hNJ)
        (Subgroup.map_mono hJI) with h | h
      · left
        have h' := congrArg (Subgroup.map (g⁻¹).toMonoidHom) h
        rwa [w16g_map_map_inv, w16g_map_map_inv] at h'
      · right
        have h' := congrArg (Subgroup.map (g⁻¹).toMonoidHom) h
        rwa [w16g_map_map_inv, w16g_map_map_inv] at h'
  · rintro ⟨hlt, hIstab, hNstab, hirr⟩
    refine ⟨(Subgroup.map_lt_map_iff_of_injective g.injective).mpr hlt, ?_, ?_, ?_⟩
    · intro x' hx' u' hu'
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hx'
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hu'
      exact Subgroup.mem_map.mpr ⟨x u, hIstab x hx u hu,
        by simp [MulAut.conj_apply, MulAut.mul_apply]⟩
    · intro x' hx' u' hu'
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hx'
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hu'
      exact Subgroup.mem_map.mpr ⟨x u, hNstab x hx u hu,
        by simp [MulAut.conj_apply, MulAut.mul_apply]⟩
    · intro J' hJ'stab hNJ' hJ'I
      have hJstab : StableUnder X (J'.map (g⁻¹).toMonoidHom) := by
        intro x hx v hv
        obtain ⟨u', hu', rfl⟩ := Subgroup.mem_map.mp hv
        have hx' : g * x * g⁻¹ ∈ X.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
        have hmem := hJ'stab _ hx' _ hu'
        exact Subgroup.mem_map.mpr ⟨(g * x * g⁻¹) u', hmem,
          by simp [MulAut.mul_apply]⟩
      have hNJ : N ≤ J'.map (g⁻¹).toMonoidHom := by
        have h := Subgroup.map_mono (f := (g⁻¹).toMonoidHom) hNJ'
        rwa [w16g_map_map_inv] at h
      have hJI : J'.map (g⁻¹).toMonoidHom ≤ I := by
        have h := Subgroup.map_mono (f := (g⁻¹).toMonoidHom) hJ'I
        rwa [w16g_map_map_inv] at h
      rcases hirr (J'.map (g⁻¹).toMonoidHom) hJstab hNJ hJI with h | h
      · left
        have h' := congrArg (Subgroup.map g.toMonoidHom) h
        rwa [w16g_map_map_inv'] at h'
      · right
        have h' := congrArg (Subgroup.map g.toMonoidHom) h
        rwa [w16g_map_map_inv'] at h'

omit [Finite W] in
private theorem w1369_perfect_chain (R : Subgroup (MulAut W)) (hR : ⁅R, R⁆ = R)
    (Y₀ Y₁ Y : Subgroup W) (h1 : commSub Y₁ R ≤ Y₀) (h2 : commSub Y R ≤ Y₁) :
    commSub Y R ≤ Y₀ := by
  rw [commSub, Subgroup.closure_le]
  rintro _ ⟨r, hr, y, hy, rfl⟩
  exact w16g_mem_perfect_chain R hR Y₀ Y₁ Y h1 h2 hr hy

omit [Finite W] in
theorem irr_stab {L : Subgroup (MulAut W)} {g : MulAut W}
    (hg : g ∈ Subgroup.normalizer (L : Set (MulAut W))) :
    (Wd L).map g.toMonoidHom = Wd L ∧ (Cd L).map g.toMonoidHom = Cd L ∧
      ∀ I ∈ irrSet L, I.map g.toMonoidHom ∈ irrSet L := by
  have hLmap : L.map (MulAut.conj g).toMonoidHom = L :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  have hWd : (Wd L).map g.toMonoidHom = Wd L := by
    have h := UniquenessCase.PartTwo.c23a_commSub_map (⊤ : Subgroup W) L g
    rw [Subgroup.map_top_of_surjective g.toMonoidHom g.surjective, hLmap] at h
    exact h.symm
  have hCd : (Cd L).map g.toMonoidHom = Cd L := by
    show (commSub ⊤ L ⊓ fixV L).map g.toMonoidHom = commSub ⊤ L ⊓ fixV L
    rw [Subgroup.map_inf _ _ _ g.injective, hWd, ← fixV_map_conj_eq L g, hLmap]
  refine ⟨hWd, hCd, fun I hI => ?_⟩
  obtain ⟨hIcomm, hIirr⟩ := hI
  refine ⟨?_, ?_⟩
  · have h := UniquenessCase.PartTwo.c23a_commSub_map I L g
    rw [hLmap] at h
    rw [h, hIcomm]
  · have h := (w1369_isIrrOn_map_conj_iff L I (I ⊓ fixV L) g).mpr hIirr
    rw [hLmap, Subgroup.map_inf _ _ _ g.injective, ← fixV_map_conj_eq L g, hLmap] at h
    exact h

omit [Finite W] in
theorem irr_to_sect (_hw2 : ∀ w : W, w ^ 2 = 1) (L : Subgroup (MulAut W)) {I : Subgroup W}
    (hI : I ∈ irrSet L) :
    I ≤ Wd L ∧ Cd L ≤ I ⊔ Cd L ∧ I ⊔ Cd L ≤ Wd L ∧ IsIrrOn L (I ⊔ Cd L) (Cd L) ∧
      commSub (I ⊔ Cd L) L = I := by
  obtain ⟨hIcomm, hCI, hIstab, _, hirr⟩ := hI
  have hIleWd : I ≤ Wd L := by
    have h := commSub_mono (le_top : I ≤ ⊤) (le_rfl : L ≤ L)
    rwa [hIcomm] at h
  have hIfix : I ⊓ Cd L = I ⊓ fixV L := by
    show I ⊓ (commSub ⊤ L ⊓ fixV L) = I ⊓ fixV L
    rw [← inf_assoc, inf_eq_left.mpr hIleWd]
  have hCdstab : StableUnder L (Cd L) := by
    show StableUnder L (commSub ⊤ L ⊓ fixV L)
    exact w1369_stableUnder_inf
      (UniquenessCase.PartTwo.s16t3_stableUnder_commSub (U := ⊤) (by intro x hx u hu; trivial))
      (w1369_stableUnder_fixV L)
  have hCd_bot : commSub (Cd L) L = ⊥ := commSub_eq_bot_iff.mpr inf_le_right
  have hCd_lt : Cd L < I ⊔ Cd L := by
    have h : Cd L ⊓ I < I := by
      rw [inf_comm, hIfix]
      exact hCI
    have h' := (w1369_inf_lt_iff_lt_sup (a := Cd L) (b := I)).mp h
    rwa [sup_comm] at h'
  refine ⟨hIleWd, le_sup_right, sup_le hIleWd inf_le_left, ?_, ?_⟩
  · refine ⟨hCd_lt, w1369_stableUnder_sup hIstab hCdstab, hCdstab, ?_⟩
    intro J hJstab hCdJ hJle
    have hJstab' : StableUnder L (J ⊓ I) := w1369_stableUnder_inf hJstab hIstab
    have hle : I ⊓ fixV L ≤ J ⊓ I := by
      rw [← hIfix]
      exact le_inf (inf_le_right.trans hCdJ) inf_le_left
    rcases hirr (J ⊓ I) hJstab' hle inf_le_right with h | h
    · left
      have hinf : J ⊓ I ≤ Cd L := by
        rw [h, ← hIfix]
        exact inf_le_right
      have hsup' : J ≤ Cd L ⊔ I := by
        rw [sup_comm]
        exact hJle
      exact (eq_of_le_of_inf_le_of_le_sup hCdJ hinf hsup').symm
    · right
      have hIleJ : I ≤ J := by
        rw [← h]
        exact inf_le_left
      exact le_antisymm hJle (sup_le hIleJ hCdJ)
  · have h1 := w1369_commSub_sup I (Cd L) L
    rw [hCd_bot, sup_bot_eq] at h1
    exact h1.trans hIcomm

omit [Finite W] in
theorem sect_to_irr (_hw2 : ∀ w : W, w ^ 2 = 1) {L : Subgroup (MulAut W)} (hLp : ⁅L, L⁆ = L)
    {M : Subgroup W} (hCM : Cd L ≤ M) (hMW : M ≤ Wd L) (hM : IsIrrOn L M (Cd L)) :
    commSub M L ∈ irrSet L ∧ commSub M L ⊔ Cd L = M := by
  obtain ⟨hCdM, hMstab, hCdstab, hirr⟩ := hM
  have hI'leM : commSub M L ≤ M := commSub_le_of_invariant hMstab
  have hI'stab : StableUnder L (commSub M L) := UniquenessCase.PartTwo.s16t3_stableUnder_commSub hMstab
  have hCd_bot : commSub (Cd L) L = ⊥ := commSub_eq_bot_iff.mpr inf_le_right
  have hsup : commSub M L ⊔ Cd L = M := by
    have hstable : StableUnder L (commSub M L ⊔ Cd L) :=
      w1369_stableUnder_sup hI'stab hCdstab
    have hle : commSub M L ⊔ Cd L ≤ M := sup_le hI'leM hCM
    rcases hirr (commSub M L ⊔ Cd L) hstable le_sup_right hle with h | h
    · exfalso
      have hI'leCd : commSub M L ≤ Cd L := by rw [← h]; exact le_sup_left
      have hbot : commSub (commSub M L) L = ⊥ :=
        commSub_eq_bot_iff.mpr (hI'leCd.trans inf_le_right)
      have hI'bot : commSub M L = ⊥ :=
        le_bot_iff.mp (w1369_perfect_chain L hLp ⊥ (commSub M L) M (le_of_eq hbot) le_rfl)
      have hMfix : M ≤ fixV L := commSub_eq_bot_iff.mp hI'bot
      exact (not_lt_of_ge (le_inf hMW hMfix)) hCdM
    · exact h
  have hI'eq : commSub (commSub M L) L = commSub M L := by
    have h1 := w1369_commSub_sup (commSub M L) (Cd L) L
    rw [hsup, hCd_bot, sup_bot_eq] at h1
    exact h1.symm
  have hI'leWd : commSub M L ≤ Wd L := hI'leM.trans hMW
  have hI'fix : commSub M L ⊓ Cd L = commSub M L ⊓ fixV L := by
    show commSub M L ⊓ (commSub ⊤ L ⊓ fixV L) = commSub M L ⊓ fixV L
    rw [← inf_assoc, inf_eq_left.mpr hI'leWd]
  have hlt : commSub M L ⊓ Cd L < commSub M L := by
    have hCdlt : Cd L < Cd L ⊔ commSub M L := by
      rw [sup_comm, hsup]
      exact hCdM
    have h := (w1369_inf_lt_iff_lt_sup (a := Cd L) (b := commSub M L)).mpr hCdlt
    rwa [inf_comm] at h
  have hI'irr : IsIrrOn L (commSub M L) (commSub M L ⊓ fixV L) := by
    refine ⟨hI'fix ▸ hlt, hI'stab,
      w1369_stableUnder_inf hI'stab (w1369_stableUnder_fixV L), ?_⟩
    intro J hJstab hI'fixJ hJI'
    have hJsup_stab : StableUnder L (J ⊔ Cd L) := w1369_stableUnder_sup hJstab hCdstab
    have hJsup_le : J ⊔ Cd L ≤ M := sup_le (hJI'.trans hI'leM) hCM
    rcases hirr (J ⊔ Cd L) hJsup_stab le_sup_right hJsup_le with h | h
    · left
      have hJleCd : J ≤ Cd L := by rw [← h]; exact le_sup_left
      exact le_antisymm (hI'fix ▸ le_inf hJI' hJleCd) hI'fixJ
    · right
      have hinf : commSub M L ⊓ Cd L ≤ J := by
        rw [hI'fix]
        exact hI'fixJ
      have hsup' : commSub M L ≤ J ⊔ Cd L := by
        rw [h]
        exact hI'leM
      exact eq_of_le_of_inf_le_of_le_sup hJI' hinf hsup'
  exact ⟨⟨hI'eq, hI'irr⟩, hsup⟩

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
