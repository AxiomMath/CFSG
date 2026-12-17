module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3Fix
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenFixHalfDim
public import CFSG.Quasithin.Background.B5Sec

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W] [Finite W]

theorem s16h_rk_fixV_autSec_commSub_zpowers {V : Type} [CommGroup V] [Finite V]
    {τ : MulAut V} {W U : Subgroup V}
    (hτW : Subgroup.zpowers τ ≤ stabSub W) (hτU : Subgroup.zpowers τ ≤ stabSub U) :
    rk ↥(fixV (autSec (Subgroup.zpowers τ) W U)) +
      rk ↥(commSub (⊤ : Subgroup (Sec W U)) (autSec (Subgroup.zpowers τ) W U)) =
      rk ↥(⊤ : Subgroup (Sec W U)) := by
  let X : Subgroup (MulAut V) := Subgroup.zpowers τ
  let τ' : ↥X := ⟨τ, Subgroup.mem_zpowers τ⟩
  let g : MulAut (Sec W U) := CFSG.Quasithin.B5.secHom X hτW hτU τ'
  have htop : (⊤ : Subgroup ↥X) = Subgroup.zpowers τ' := by
    refine le_antisymm ?_ le_top
    intro y hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext (by simpa using hn)⟩
  have hA : autSec X W U = Subgroup.zpowers g := by
    rw [← CFSG.Quasithin.B5.range_secHom X hτW hτU, MonoidHom.range_eq_map, htop,
      MonoidHom.map_zpowers]
  have h := rk_commV_add_rk_fixV g
  rw [commV_eq_commSub] at h
  rw [← hA] at h
  dsimp only [X] at h
  rw [rk_top]
  simpa [add_comm] using h

theorem s16h_e3_l3_sum_rank (L : Subgroup (MulAut W)) (U Z : Subgroup W) (k : ℕ)
    (h : s16h_H5L3Sum L U Z k) : rk ↥U = rk ↥Z + 3 * k := by
  obtain ⟨-, hsum⟩ := h
  have hm : ∀ I : Subgroup W, BinaryNaturalSL L I Z 3 1 → rk ↥I = rk ↥Z + 3 := by
    intro I hI
    obtain ⟨K, hField, hFin, hK, hreal⟩ := hI
    have := s16fh_rk_of_realizes_nat (d := 3) (a := 1) hK hreal
    simpa using this
  have hle := s16h_rk_sumOfNat_le (m := 3) hsum hm
  have hge := s16fh_rk_sumOfNat_ge (N := fun H I Z => BinaryNaturalSL H I Z 3 1) hsum hm
  omega

theorem s16h_e3_l3_sum_rank_four (L : Subgroup (MulAut W)) (U Z : Subgroup W) (k : ℕ)
    (h : s16h_H5L3Sum L U Z k) (hd : rk ↥Z = k) : rk ↥U = 4 * k := by
  have h1 := s16h_e3_l3_sum_rank L U Z k h
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
