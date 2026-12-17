module

public import CFSG.SignalizerFunctorTheorem.McBride.Models.PSL2Even.S3
import CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo
import CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo.Arithmetic
import CFSG.Walter.PSL2Facts.Even
import CFSG.SignalizerFunctorTheorem.McBride.Models.PSL2Even.Arithmetic
import CFSG.Shared.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14

public section

open CFSG.Open
open scoped MatrixGroups

namespace CFSG.SignalizerFunctorTheorem.McBride.PSL2Even

open CFSG.SignalizerFunctorTheorem.NearModels CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo

section Setup

variable {p : ℕ}

theorem odd_of_coprime (hp : p.Prime)
    (hcop : Nat.Coprime p (Nat.card PSL(2, GaloisField 2 p))) : Odd p :=
  odd_of_coprime_natCard_psl2 _ hp hcop

theorem ne_three_of_coprime (hp : p.Prime)
    (hcop : Nat.Coprime p (Nat.card PSL(2, GaloisField 2 p))) : p ≠ 3 := by
  rintro rfl
  rw [EvenSporadicStandard.J1Std.WalterArith.card_psl2_two_pow hp.ne_zero] at hcop
  norm_num [Nat.Coprime] at hcop

theorem not_nine_dvd_card_of_coprime (hp : p.Prime)
    (hcop : Nat.Coprime p (Nat.card PSL(2, GaloisField 2 p))) :
    ¬ 9 ∣ Nat.card PSL(2, GaloisField 2 p) := by
  rw [EvenSporadicStandard.J1Std.WalterArith.card_psl2_two_pow hp.ne_zero]
  exact not_nine_dvd_card hp (odd_of_coprime hp hcop) (ne_three_of_coprime hp hcop)

theorem isSimpleGroup_of_prime (hp : p.Prime) : IsSimpleGroup PSL(2, GaloisField 2 p) := by
  refine Matrix.ProjectiveSpecialLinearGroup.rank_two_simple ?_
  rw [GaloisField.card 2 p hp.ne_zero]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.two_le

theorem card_fixed (hp : p.Prime) (hcop : Nat.Coprime p (Nat.card PSL(2, GaloisField 2 p)))
    (f : MulAut PSL(2, GaloisField 2 p)) (hf : orderOf f = p) :
    Nat.card (signalizerFixedSubgroup f) = 6 := by
  obtain ⟨e⟩ := psl2_fixedSubgroup_mulEquiv 2 hp hcop f hf
  rw [Nat.card_congr e.toEquiv,
    Nat.card_congr (CFSG.Walter.psl2MulEquivSL2OfCharTwo (K := ZMod 2)).toEquiv]
  have : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 2 ^ 1 * 3 ^ 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [this]
  norm_num

theorem hY2_of_charTwo : ∀ u : PSL(2, GaloisField 2 p), orderOf u = 2 →
    IsPGroup 2 (Subgroup.centralizer ({u} : Set PSL(2, GaloisField 2 p))) :=
  fun _ hu => CFSG.Walter.psl2_centralizer_isPGroup_of_charTwo hu

theorem exists_S3Data_of_coprime (hp : p.Prime)
    (hcop : Nat.Coprime p (Nat.card PSL(2, GaloisField 2 p)))
    (f : MulAut PSL(2, GaloisField 2 p)) (hf : orderOf f = p) :
    ∃ c t : PSL(2, GaloisField 2 p), S3Data f c t :=
  exists_S3Data f hY2_of_charTwo (card_fixed hp hcop f hf)

end Setup

end CFSG.SignalizerFunctorTheorem.McBride.PSL2Even
