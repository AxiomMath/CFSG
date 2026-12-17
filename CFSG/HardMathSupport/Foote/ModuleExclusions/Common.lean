module

public import CFSG.CGT.PushingUpLit.CGT6M.FiveInspCover
import CFSG.Shared.Open.Defs
import CFSG.Shared.Open.GriessAllModelsStatement

public section

namespace CFSG.HardMathSupport.Foote.ModuleExclusions

open CFSG CFSG.Open CFSG.CGT.PushingUpLit.CGT6M

theorem five_not_dvd_center_aux (hGA : CFSG.Open.GriessAllModelsStatement) {L : Type}
    [Group L] [Finite L] (hq : CFSG.IsQuasisimple L) {t : CFSG.Assembly.LowTwoRank.StatedLieTag}
    {n f : ℕ} (hf : 1 ≤ f)
    (hmod : CFSG.Assembly.LowTwoRank.StatedClassicalModel (L ⧸ Subgroup.center L) t n 5 f) :
    ¬ 5 ∣ Nat.card (Subgroup.center L) := by
  intro h5
  have hd := Quasithin.RonanF918.card_center_dvd_table_of_model hGA hq hmod
  have h5f : 5 ∣ 5 ^ f := dvd_pow_self 5 (by omega)
  have hpos : 0 < 5 ^ f := by positivity
  rcases CFSG.RankThree.PartOne.prime_dvd_table Nat.prime_five (by norm_num) (h5.trans hd) with
    ⟨-, -, h⟩ | ⟨-, -, h⟩
  · have h1 := Nat.dvd_sub h5f h
    have h2 : 5 ^ f - (5 ^ f - 1) = 1 := by omega
    rw [h2] at h1
    omega
  · have h1 := (Nat.dvd_add_right h5f).mp h
    omega

theorem coverInv_of_inverts (hGA : CFSG.Open.GriessAllModelsStatement) {Q : Type} [Group Q]
    {t : StatedLieTag} {n f : ℕ} (hf : 1 ≤ f) (hQ : StatedClassicalModel Q t n 5 f)
    (hinv : ∀ w : Q, w ≠ 1 → w * w = 1 → InvData Q w) : CoverInv Q :=
  coverInv_of_data hinv fun _L _ _ hq _hodd he =>
    five_not_dvd_center_aux hGA (Quasithin.E2.isQuasisimple_of_open hq) hf
      (StatedAPI.statedClassicalModel_of_mulEquiv he.some.symm hQ)

end CFSG.HardMathSupport.Foote.ModuleExclusions
