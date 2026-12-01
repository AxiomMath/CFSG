module

public import CFSG.Sporadic.Schreier.LyData
public import CFSG.RankThree.Native.LyFiveProg
public import CFSG.RankThree.Native.LyFiveTheory

public noncomputable section

namespace CFSG.Sporadic.Ly.Omega

open CFSG.Sporadic.LySchreier CFSG.RankThree.Native CFSG.RankThree.PartOne.LyFive

@[expose] def fiveA (hseed : LySeed) : J hseed :=
  fiveSlpRun lyFiveProg (fiveInit (a hseed) (b hseed)) 1

@[expose] def fiveB (hseed : LySeed) : J hseed :=
  fiveSlpRun lyFiveProg (fiveInit (a hseed) (b hseed)) 2

@[expose] def fiveX (hseed : LySeed) : J hseed := fiveA hseed ^ 5

@[expose] def fiveV (hseed : LySeed) (i : Fin 4) : J hseed :=
  fiveWord (fiveA hseed) (fiveB hseed) (lyFiveVWords i)

@[expose] def fiveY (hseed : LySeed) : J hseed := fiveV hseed 0 * fiveV hseed 1

@[expose] def fiveEl (hseed : LySeed) (n : ℕ) : J hseed :=
  fiveA hseed ^ (n / 3125) * fiveNF (fiveX hseed) (fiveV hseed)
    (fiveDigits (n % 3125)).1 (fiveDigits (n % 3125)).2

@[expose] def LyFiveFacts (hseed : LySeed) : Prop :=
  (evalWord (seedFam hseed) xWord)⁻¹ * fiveX hseed * evalWord (seedFam hseed) xWord ∈ lyH hseed ∧
    (evalWord (seedFam hseed) y3Word)⁻¹ * fiveY hseed * evalWord (seedFam hseed) y3Word ∈ lyH hseed ∧
    (evalWord (seedFam hseed) y1Word)⁻¹ * fiveY hseed * evalWord (seedFam hseed) y1Word ∈ lyH hseed ∧
    (∃ g : J hseed, g * lyTA hseed * g⁻¹ = fiveX hseed) ∧
      (∃ g : J hseed, g * lyTB hseed * g⁻¹ = fiveY hseed) ∧
    ∀ n < 15625, fiveEl hseed n ≠ 1 → fiveEl hseed n ^ 5 = 1 →
      ∃ g : J hseed, ∃ r ∈ ({fiveX hseed, fiveY hseed} : Set (J hseed)), ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧
        g * fiveEl hseed n * g⁻¹ = r ^ m

end CFSG.Sporadic.Ly.Omega
