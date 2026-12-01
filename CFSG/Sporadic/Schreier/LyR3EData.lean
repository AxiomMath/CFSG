module

public import Certificates.Certificate3085

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly

@[expose] def r3eH (hseed : LySeed) : J hseed :=
  (a hseed * b hseed) * lyz hseed * (a hseed * b hseed)⁻¹

@[expose] def r3eG (hseed : LySeed) : J hseed :=
  (r3eH hseed * lyf hseed) ^ 7 * (lyz hseed * r3eH hseed) ^ 4

@[expose] def r3eWords : List (List ℤ) :=
  [[12], [6, 6, -12, 8, 10, 9], [5, 5, 5, 9, 6, 10, -11], [6, -11],
    [-6, 5, -6, -6, 7, 6, 8, 10, 9, 12, 11, 12], [2, 12, 1, -8, 6, -11, -12]]

@[expose] def r3eD (hseed : LySeed) (k : ℕ) : J hseed :=
  evalWord (cStar hseed) (r3eWords.getD k [])

@[expose] def r3eD0 (hseed : LySeed) :
    Subgroup (J hseed) := Subgroup.closure ({lyz hseed, lyf hseed} ∪ r3eD hseed '' Set.Iio 6)

@[expose] def r3eC (hseed : LySeed) : J hseed := cStar hseed 3

@[expose] def r3ePowerWord : List ℤ := [4]

@[expose] def r3eExponent : ℕ := 18

@[expose] def r3eSubst (hseed : LySeed) :
    List (J hseed) :=
  [1, lyz hseed, lyf hseed, lyz hseed * lyf hseed].map fun δ => r3eC hseed * δ * r3eG hseed

@[expose] def r3eFusionWord : List ℤ := [3, 2, 3, 2]

@[expose] def r3eFusion (hseed : LySeed) : J hseed :=
  evalWord (fun k => if h : k < 6 then sylowGen hseed ⟨k, h⟩ else 1) r3eFusionWord

theorem involution_pointwise_kernel_data (hseed : LySeed) :
    r3eH hseed = (a hseed * b hseed) * lyz hseed * (a hseed * b hseed)⁻¹ ∧
    r3eG hseed = (r3eH hseed * lyf hseed) ^ 7 * (lyz hseed * r3eH hseed) ^ 4 ∧
    r3eWords = [[12], [6, 6, -12, 8, 10, 9], [5, 5, 5, 9, 6, 10, -11], [6, -11],
      [-6, 5, -6, -6, 7, 6, 8, 10, 9, 12, 11, 12], [2, 12, 1, -8, 6, -11, -12]] ∧
    (∀ k, r3eD hseed k = evalWord (cStar hseed) (r3eWords.getD k [])) ∧
    r3eD0 hseed = Subgroup.closure ({lyz hseed, lyf hseed} ∪ r3eD hseed '' Set.Iio 6) ∧
    r3eC hseed = cStar hseed 3 ∧
    r3eC hseed = evalWord (cStar hseed) r3ePowerWord ∧ r3eExponent = 18 ∧
    r3eSubst hseed = [r3eC hseed * 1 * r3eG hseed, r3eC hseed * lyz hseed * r3eG hseed,
      r3eC hseed * lyf hseed * r3eG hseed,
      r3eC hseed * (lyz hseed * lyf hseed) * r3eG hseed] ∧
    r3eFusion hseed =
      evalWord (fun k => if h : k < 6 then sylowGen hseed ⟨k, h⟩ else 1) [3, 2, 3, 2] := by
  refine ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp [r3eC, r3ePowerWord, evalWord, letterVal]

end CFSG.Sporadic.LySchreier
