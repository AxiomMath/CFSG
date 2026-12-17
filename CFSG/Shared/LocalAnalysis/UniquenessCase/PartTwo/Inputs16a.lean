module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs16a
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154Table

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup

public theorem s16h_zpRow_of_conc4_133 {W : Type} [CommGroup W]
    {A L : Subgroup (MulAut W)} {t : MulAut W} {p : ℕ}
    (hp : p.Prime) (hL : Nat.card ↥L = p) (h : Conc4_133 A t L) :
    s16h_ZpRow p (rk ↥(commSub (⊤ : Subgroup W) L)) := by
  obtain ⟨q, -, -, -, -, hrows⟩ := h
  unfold s16h_ZpRow
  rcases hrows with ⟨hcyc, hr⟩ | ⟨hcyc, hr⟩ | ⟨hP, hr⟩ | ⟨hE, hr, -, -⟩ | ⟨hcyc, hr⟩ |
    ⟨r, m, -, hr2, hE, -, -⟩ | ⟨hE, hr, -⟩
  · exact Or.inl ⟨hL.symm.trans hcyc.2, hr⟩
  · exact Or.inr (Or.inl ⟨hL.symm.trans hcyc.2, hr⟩)
  · exfalso
    have h3p : 3 ^ 3 = p := hP.2.1.symm.trans hL
    exact absurd (hp.pow_eq_iff.mp h3p).2 (by norm_num)
  · exfalso
    have h32p : 3 ^ 2 = p := (He16.card_isElemAbelianOfRank hE).symm.trans hL
    exact absurd (hp.pow_eq_iff.mp h32p).2 (by norm_num)
  · exact Or.inr (Or.inr ⟨hL.symm.trans hcyc.2, hr⟩)
  · exfalso
    have hqp : q ^ r = p := (He16.card_isElemAbelianOfRank hE).symm.trans hL
    have hr1 : r = 1 := (hp.pow_eq_iff.mp hqp).2
    omega
  · exfalso
    have h32p : 3 ^ 2 = p := (He16.card_isElemAbelianOfRank hE).symm.trans hL
    exact absurd (hp.pow_eq_iff.mp h32p).2 (by norm_num)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
