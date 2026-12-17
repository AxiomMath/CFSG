module

public import Mathlib.Logic.Equiv.Defs
import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDkRootsPairs
import CFSG.Timmesfeld.ARS.CaseOAWeyl

namespace CFSG.StandardType

public theorem exists_perm_four {k : ℕ} {a b c d a' b' c' d' : Fin k} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hab' : a' ≠ b')
    (hcd' : c' ≠ d') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d') :
    ∃ σ : Equiv.Perm (Fin k), σ a = a' ∧ σ b = b' ∧ σ c = c' ∧ σ d = d' := by
  have := hab.symm; have := hcd.symm; have := hac.symm; have := had.symm; have := hbc.symm
  have := hbd.symm; have := hab'.symm; have := hcd'.symm; have := hac'.symm
  have := had'.symm; have := hbc'.symm; have := hbd'.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![a, b, c, d] ![a', b', c', d']
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  exact ⟨σ, by simpa using hσ 0, by simpa using hσ 1, by simpa using hσ 2, by simpa using hσ 3⟩

end CFSG.StandardType
