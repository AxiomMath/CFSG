module

public import Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

theorem s16e_d5_pow_fix {W : Type} [CommGroup W] {ξ : MulAut W} (hξ : ξ ^ 3 = 1)
    {Z : Subgroup W} (hfix : ∀ z ∈ Z, ξ z = z → z = 1) {e : ℕ} (he0 : 0 < e) (he : e < 3) :
    ∀ z ∈ Z, (ξ ^ e) z = z → z = 1 := by
  have he12 : e = 1 ∨ e = 2 := by omega
  rcases he12 with rfl | rfl
  · intro z hz hze
    exact hfix z hz (by simpa [pow_one] using hze)
  · intro z hz hze
    apply hfix z hz
    have h1 : ξ z = ξ ((ξ ^ 2) z) := by rw [hze]
    rw [show (ξ ^ 2) z = ξ (ξ z) by rw [pow_two, MulAut.mul_apply]] at h1
    exact h1.trans (aut_cube_apply hξ z)

theorem s16e_d5_pow_eq_on {W : Type} [CommGroup W] {Z : Subgroup W} (hZ : Nat.card ↥Z = 4)
    {ξ : MulAut W} (hξ : ξ ^ 3 = 1) (hfix : ∀ z ∈ Z, ξ z = z → z = 1) {e e' : ℕ} (he : e < 3)
    (he' : e' < 3) (h : ∀ z ∈ Z, (ξ ^ e) z = (ξ ^ e') z) : e = e' := by
  rcases le_total e e' with hle | hle
  · set d := e' - e with hd
    have he'e : e' = e + d := by omega
    have hd3 : d < 3 := by omega
    have hdz : ∀ z ∈ Z, (ξ ^ d) z = z := by
      intro z hz
      have hz' := h z hz
      rw [he'e, pow_add, MulAut.mul_apply] at hz'
      exact ((ξ ^ e).injective hz').symm
    have hd012 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd012 with hd0 | hd1 | hd2
    · omega
    · exfalso
      have hbot : Z = ⊥ := (Subgroup.eq_bot_iff_forall Z).mpr fun z hz =>
        s16e_d5_pow_fix hξ hfix (e := d) (by omega) hd3 z hz (hdz z hz)
      have hcard : Nat.card ↥Z = 1 := (Subgroup.eq_bot_iff_card Z).mp hbot
      omega
    · exfalso
      have hbot : Z = ⊥ := (Subgroup.eq_bot_iff_forall Z).mpr fun z hz =>
        s16e_d5_pow_fix hξ hfix (e := d) (by omega) hd3 z hz (hdz z hz)
      have hcard : Nat.card ↥Z = 1 := (Subgroup.eq_bot_iff_card Z).mp hbot
      omega
  · set d := e - e' with hd
    have he'e : e = e' + d := by omega
    have hd3 : d < 3 := by omega
    have hdz : ∀ z ∈ Z, (ξ ^ d) z = z := by
      intro z hz
      have hz' := h z hz
      rw [he'e, pow_add, MulAut.mul_apply] at hz'
      exact (ξ ^ e').injective hz'
    have hd012 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd012 with hd0 | hd1 | hd2
    · omega
    · exfalso
      have hbot : Z = ⊥ := (Subgroup.eq_bot_iff_forall Z).mpr fun z hz =>
        s16e_d5_pow_fix hξ hfix (e := d) (by omega) hd3 z hz (hdz z hz)
      have hcard : Nat.card ↥Z = 1 := (Subgroup.eq_bot_iff_card Z).mp hbot
      omega
    · exfalso
      have hbot : Z = ⊥ := (Subgroup.eq_bot_iff_forall Z).mpr fun z hz =>
        s16e_d5_pow_fix hξ hfix (e := d) (by omega) hd3 z hz (hdz z hz)
      have hcard : Nat.card ↥Z = 1 := (Subgroup.eq_bot_iff_card Z).mp hbot
      omega

theorem s16e_d5_schur_local {W : Type} [CommGroup W] {Z : Subgroup W} (hZ : Nat.card ↥Z = 4)
    {ξ g : MulAut W} (hξ : ξ ^ 3 = 1) (hξZ : ∀ z ∈ Z, ξ z ∈ Z)
    (hfix : ∀ z ∈ Z, ξ z = z → z = 1) (hgZ : ∀ z ∈ Z, g z ∈ Z)
    (hcomm : ∀ z ∈ Z, g (ξ z) = ξ (g z)) :
    ∃ e : ℕ, e < 3 ∧ ∀ z ∈ Z, g z = (ξ ^ e) z := by
  have : Finite ↥Z := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial ↥Z := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  obtain ⟨z0, hz0ne1⟩ := exists_ne (1 : ↥Z)
  have hz0Z : (z0 : W) ∈ Z := z0.2
  have hz01 : (z0 : W) ≠ 1 := fun h => hz0ne1 (Subtype.ext h)
  have hex := s16e_d5_orbit_exhaust hZ hξ hξZ hfix hz0Z hz01
  have hgz0Z : g (z0 : W) ∈ Z := hgZ _ hz0Z
  have hgne1 : g (z0 : W) ≠ 1 := by
    intro h
    exact hz01 (g.injective (by rw [h, map_one]))
  obtain ⟨e, he3, hee⟩ : ∃ e : ℕ, e < 3 ∧ g (z0 : W) = (ξ ^ e) (z0 : W) := by
    rcases hex (g (z0 : W)) hgz0Z with h | h | h | h
    · exact absurd h hgne1
    · exact ⟨0, by decide, by rw [h, pow_zero, MulAut.one_apply]⟩
    · exact ⟨1, by decide, by rw [h, pow_one]⟩
    · refine ⟨2, by decide, ?_⟩
      rw [h]
      exact (show (ξ ^ 2) (z0 : W) = ξ (ξ (z0 : W)) by
        rw [pow_two, MulAut.mul_apply]).symm
  refine ⟨e, he3, fun z hz => ?_⟩
  rcases hex z hz with h | h | h | h
  · simp [h]
  · rw [h, hee]
  · rw [h, hcomm (z0 : W) hz0Z, hee]
    exact (by simpa [pow_one] using (pow_pow_apply_comm ξ e 1 (z0 : W)).symm)
  · rw [h, hcomm (ξ (z0 : W)) (hξZ (z0 : W) hz0Z), hcomm (z0 : W) hz0Z, hee]
    have h2 : (ξ ^ e) (ξ (ξ (z0 : W))) = (ξ ^ 2) ((ξ ^ e) (z0 : W)) := by
      rw [show ξ (ξ (z0 : W)) = (ξ ^ 2) (z0 : W) by rw [pow_two, MulAut.mul_apply],
        pow_pow_apply_comm ξ e 2 (z0 : W)]
    rw [h2]
    conv_lhs => rw [← MulAut.mul_apply, ← pow_two]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
