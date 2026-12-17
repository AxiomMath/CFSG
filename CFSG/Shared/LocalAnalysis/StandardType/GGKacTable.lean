module

public import CFSG.LocalAnalysis.StandardType.GGKacTable
import CFSG.Mathlib.Data.Nat.Init

namespace CFSG.StandardType.E6Centralizer1585
open CFSG
open CFSG.Assembly
open CFSG.StandardType

public lemma ltrv4d1_label_transfer (fam : LargeEvenLieTag) (rank twv k n : ℕ) (hn : 2 ≤ n)
    (t : LargeEvenLieTag) (r : ℕ) :
    (k0LabelOf fam rank twv (k * n)).lab = ⟨t, r, n⟩ ↔
      (k0LabelOf fam rank twv (k * 2)).lab = ⟨t, r, 2⟩ := by
  have h2 : k * 2 ≠ 1 := by omega
  have hn1 : k * n ≠ 1 := by
    intro h
    have hdiv : n ∣ 1 := ⟨k, by rw [mul_comm]; exact h.symm⟩
    have hle : n ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  rw [ltrv4d1_label_lab fam rank twv (k * n) hn1,
    ltrv4d1_label_lab fam rank twv (k * 2) h2]
  constructor
  · intro h
    injection h with h1 h2' h3
    have hk : k = 1 := ltrv4d1_mul_eq_self (by omega) h3
    subst hk
    rw [h1, h2']
  · intro h
    injection h with h1 h2' h3
    have hk : k = 1 := by omega
    subst hk
    rw [h1, h2']
    rw [one_mul]

end CFSG.StandardType.E6Centralizer1585
