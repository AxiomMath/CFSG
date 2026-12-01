module

public import CFSG.Sporadic.Schreier.LyData
public import CFSG.Sporadic.Fi23.SlpSpec
public import Certificates.Data.GH74.LyTwoWeights
public import Certificates.Data.GH74.LyHH
public import Certificates.Data.GH74.LyGen

public section

namespace CFSG.Sporadic.Ly.Omega

open CFSG.Sporadic.Th (wordG)
open CFSG.Sporadic.Fi23 (slpG)

@[expose] noncomputable def seedLetter (hLySeed : LySeed) (z : ℤ) : J hLySeed :=
  if z = 1 then a hLySeed else if z = -1 then (a hLySeed)⁻¹ else
    if z = 2 then b hLySeed else (b hLySeed)⁻¹

@[expose] noncomputable def slpLetter (hLySeed : LySeed) (words : Array (List ℤ)) (z : ℤ) :
    J hLySeed :=
  if z.natAbs ≤ 2 then seedLetter hLySeed z
  else if 0 < z then slpG (seedLetter hLySeed) words (z.natAbs - 3)
  else (slpG (seedLetter hLySeed) words (z.natAbs - 3))⁻¹

@[expose] noncomputable def genU (hLySeed : LySeed) : J hLySeed :=
  slpG (seedLetter hLySeed) Gen.genWords 2

@[expose] noncomputable def genZ (hLySeed : LySeed) : J hLySeed :=
  slpG (seedLetter hLySeed) Gen.genWords 4

@[expose] noncomputable def genT (hLySeed : LySeed) : J hLySeed :=
  slpG (seedLetter hLySeed) Gen.genWords 5

@[expose] def LyGenFacts (hLySeed : LySeed) : Prop :=
  genU hLySeed ^ 21 = 1 ∧ genU hLySeed ^ 7 ≠ 1 ∧ genU hLySeed ^ 3 ≠ 1 ∧
    a hLySeed * genU hLySeed = genU hLySeed * a hLySeed ∧
    a hLySeed * genZ hLySeed = genZ hLySeed * a hLySeed ∧
    genU hLySeed ^ 7 * genT hLySeed = genT hLySeed * genU hLySeed ^ 7 ∧
    genZ hLySeed ^ 22 = 1 ∧ genZ hLySeed ^ 2 ≠ 1 ∧
    ∀ j, 2 ≤ j → j ≤ 6 →
      CFSG.Sporadic.LySchreier.aStar hLySeed j ∈
        Subgroup.closure {genZ hLySeed, genT hLySeed}

@[expose] def LyTwFacts (hLySeed : LySeed) : Prop :=
  ∀ r ∈ TwoWeights.twRels, wordG (slpLetter hLySeed TwoWeights.twWords) r.1 =
    wordG (slpLetter hLySeed TwoWeights.twWords) r.2

@[expose] def LyHHFacts (hLySeed : LySeed) : Prop :=
  (∀ r ∈ HH.hhRels, wordG (slpLetter hLySeed HH.hhWords) r.1 =
    wordG (slpLetter hLySeed HH.hhWords) r.2) ∧
    ∀ r ∈ HH.hhNe, wordG (slpLetter hLySeed HH.hhWords) r.1 ≠
      wordG (slpLetter hLySeed HH.hhWords) r.2.1

@[expose] def LyWordFacts (hLySeed : LySeed) : Prop :=
  LyGenFacts hLySeed ∧ LyTwFacts hLySeed ∧ LyHHFacts hLySeed

end CFSG.Sporadic.Ly.Omega
