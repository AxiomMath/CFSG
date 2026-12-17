module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14

namespace CFSG.EvenSporadicStandard.J1Std.WalterArith
open Subgroup
open scoped MatrixGroups

public theorem card_psl2_two_pow {f : ℕ} (hf : f ≠ 0) :
    Nat.card PSL(2, GaloisField 2 f) = 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
  have hcenter := CFSG.BenderSuzuki.External.huppert614_card_center_of_neg_one_eq_one
    (K := GaloisField 2 f) (CharTwo.neg_eq 1)
  have h := CFSG.BenderSuzuki.External.huppert614_card_psl_mul_center (K := GaloisField 2 f)
  rwa [hcenter, mul_one, GaloisField.card 2 f hf] at h

end CFSG.EvenSporadicStandard.J1Std.WalterArith

namespace CFSG.QuasithinUnique.K1.Alt
open CFSG
open scoped MatrixGroups

public theorem card_psl_two_four : Nat.card PSL(2, GaloisField 2 2) = 60 := by
  have hK : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  have : CharP (GaloisField 2 2) 2 := inferInstance
  have hcenter := CFSG.BenderSuzuki.External.huppert614_card_center_of_neg_one_eq_one
    (K := GaloisField 2 2) (CharTwo.neg_eq 1)
  have hcard := CFSG.BenderSuzuki.External.huppert614_card_psl_mul_center
    (K := GaloisField 2 2)
  rw [hK, hcenter] at hcard
  norm_num at hcard
  exact hcard

end CFSG.QuasithinUnique.K1.Alt
