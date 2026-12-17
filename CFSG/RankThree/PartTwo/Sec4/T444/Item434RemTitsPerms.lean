module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434RemTitsInputs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Sporadic.Schreier.TitsCert

public section

namespace CFSG.RankThree.PartTwo.Sec4.Item434RemTits

open CFSG.Sporadic.Schreier.Tits

@[expose] noncomputable def sylPerms : List (Equiv.Perm (Fin 1755)) :=
  sylWords.map (wordIn 13 titsT)

@[expose] noncomputable def bOne : Equiv.Perm (Fin 1755) := wordIn 13 titsT bOneWord

end CFSG.RankThree.PartTwo.Sec4.Item434RemTits

end

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB
open CFSG.Sporadic.Schreier.Tits
set_option linter.unusedSectionVars false

public theorem prime_eq_of_dvd_titsD {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ Nat.card titsD) : p = 3 ∨ p = 5 ∨ p = 13 := by
  rw [card_titsD] at h
  have h' : p ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by
    rwa [show (2 : ℕ) ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 = 17971200 by norm_num]
  rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h3)) hp2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
        (hp.dvd_of_dvd_pow h2)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1))

end CFSG.HardMathSupport.Dickson.SuzukiReeB
