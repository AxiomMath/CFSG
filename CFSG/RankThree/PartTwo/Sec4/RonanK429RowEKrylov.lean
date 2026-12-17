module

public import CFSG.RankThree.PartTwo.Sec4.RonanK429RowETools

public section

namespace CFSG.RankThree.PartTwo.Sec4.RonanK429E

open CFSG
open scoped Matrix

section Table

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem eq_sum_of_commute {y X kr kr' : Matrix ι ι R} {v : ι → R} {M : ι → Matrix ι ι R}
    {e : ι → ℕ} (hM : ∀ j, M j = y ^ e j) (hkr : ∀ i j, kr i j = (M j *ᵥ v) i)
    (hinv : kr' * kr = 1) (hX : X * y = y * X) :
    X = ∑ j, (kr' *ᵥ (X *ᵥ v)) j • M j := by
  have h := eq_krylovPoly_of_commute (e := e) (fun i j => (hkr i j).trans (by rw [hM])) hinv hX
  calc X = krylovPoly y kr' e (X *ᵥ v) := h
    _ = ∑ j, (kr' *ᵥ (X *ᵥ v)) j • M j := by simp only [krylovPoly, hM]

end Table

end CFSG.RankThree.PartTwo.Sec4.RonanK429E
