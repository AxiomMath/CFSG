module

public import Certificates.Data.Kernel.SortTreeKey
public import CFSG.Certificates.Kernel.SortTreeSound
import CFSG.Init.Data.Nat.Basic
import CFSG.Init.Prelude

public section

namespace CFSG.KC.SortTree

open CFSG.KLie.CT

theorem hiIncK_sound {rec : ℕ → ℕ} {n wv s : ℕ} (h : hiIncK rec n wv s = true) {i j : ℕ}
    (hi : i < n) (hj : j < n) (e : valF wv (rec i) >>> s = valF wv (rec j) >>> s) : i = j := by
  rw [hiIncK, allN_iff] at h
  have hs : ∀ i, i + 1 < n → valF wv (rec i) >>> s < valF wv (rec (i + 1)) >>> s :=
    fun i hi => blt_eq_true.1 (h i (by change i < n - 1; omega))
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd e (ne_of_lt (mono_lt (f := fun i => valF wv (rec i) >>> s) hs hij hj))
  · rfl
  · exact absurd e (ne_of_gt (mono_lt (f := fun i => valF wv (rec i) >>> s) hs hij hi))

end CFSG.KC.SortTree

end
